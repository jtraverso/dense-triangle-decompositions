module

public import R14BankInterfacePartition
public import R14ParityBankCell
public import Mathlib.Data.Finset.Sum

@[expose] public section

namespace DLP.Round14
open Finset TypedTriangle IntegralAudit

noncomputable section
open Classical

/-- Assemble the modes of the installed cells in R14 §7. The three kinds
of slots are private cell edges, internal interfaces and terminal roots.
The disjointness hypothesis is the edge-packing invariant of placement. -/
theorem bank_physical_mode {V A : Type*} {H : Host V A} {types : Set (Multiset A)}
    (m h : ℕ) (hh : h ≤ m) (Q : Finset ℕ) (hQ : Q ⊆ range m)
    (hpar : Q.card % 2 = h % 2) (p u v : ℕ → Finset (Sym2 V))
    (hdis : (↑((range (bankLength m h)).disjSum
      ((Ico 1 (bankLength m h)).disjSum (bankRequests m h Q))) :
        Set (ℕ ⊕ (ℕ ⊕ ℕ))).PairwiseDisjoint (Sum.elim p (Sum.elim v u)))
    (hcell : ∀ i ∈ range (bankLength m h), ∀ a b d : Bool,
      (a = true → i ∈ bankRequests m h Q) →
      (i = 0 → b = false) → (i+1 = bankLength m h → d = false) →
      (bit a + bit b + bit d = 0 ∨ bit a + bit b + bit d = 2) →
      ∃ F, IsDecomposition H types (p i ∪ (if a then u i else ∅) ∪
        (if b then v i else ∅) ∪ (if d then v (i+1) else ∅)) F) :
    ∃ F, IsDecomposition H types ((range (bankLength m h)).biUnion p ∪
      (Ico 1 (bankLength m h)).biUnion v ∪ (bankRequests m h Q).biUnion u) F := by
  classical
  let n := bankLength m h
  let S := bankRequests m h Q
  let s (i : ℕ) : Bool := decide (i ∈ S)
  let x := bankCarry s
  obtain ⟨hodd,hsub,heven⟩ := bank_request_parity m h hh Q hQ hpar
  change n % 2 = 1 at hodd
  change S ⊆ range n at hsub
  change (∑ i ∈ range n, bit (s i)) % 2 = 0 at heven
  let r := n - 1
  have hr : r+1 = n := by dsimp [r]; omega
  have hx : x n = false := by
    rw [← hr]
    exact bankCarry_end s r (by rwa [hr]) (by rwa [hr])
  obtain ⟨o,ho,hfibre⟩ := bank_interface_partition s r (by rwa [hr]) (by rwa [hr])
  rw [hr] at ho hfibre
  let P := (range n).disjSum ((Ico 1 n).disjSum S)
  let owner : ℕ ⊕ (ℕ ⊕ ℕ) → ℕ := Sum.elim id (Sum.elim o id)
  let E : ℕ ⊕ (ℕ ⊕ ℕ) → Finset (Sym2 V) := Sum.elim p (Sum.elim v u)
  let part (i : ℕ) := P.filter (fun k => owner k = i)
  have howner (k) (hk : k ∈ P) : owner k ∈ range n := by
    rcases k with j | (j | j)
    · simpa [P,owner] using hk
    · exact ho j (by simpa [P] using hk)
    · change j ∈ range n
      exact hsub (by simpa [P] using hk)
  have hpart (i : ℕ) (hi : i ∈ range n) :
      part i = ({i} : Finset ℕ).disjSum
        (((if !(x i) then ({i} : Finset ℕ) else ∅) ∪ (if x (i+1) then {i+1} else ∅)).disjSum
          (if s i then {i} else ∅)) := by
    ext k
    rcases k with j | (j | j)
    · simp only [part,P,owner,mem_filter,inl_mem_disjSum,Sum.elim_inl,id_eq,mem_singleton]
      exact ⟨And.right,fun h => ⟨h.symm ▸ hi,h⟩⟩
    · have hmem := Iff.of_eq (congrArg (fun F : Finset ℕ => j ∈ F) (hfibre i hi))
      simpa [part,P,owner,x] using hmem
    · simp only [part,P,owner,mem_filter,inr_mem_disjSum,Sum.elim_inr,id_eq]
      by_cases hs : i ∈ S
      · simp [s,hs, and_iff_right_of_imp (fun e : j = i => e.symm ▸ hs)]
      · simp only [s,hs,decide_false,Bool.false_eq_true,if_false,notMem_empty,iff_false]
        exact fun ⟨hj,e⟩ => hs (e ▸ hj)
  have hflatten (U W T : Finset ℕ) :
      (U.disjSum (W.disjSum T)).biUnion E = U.biUnion p ∪ W.biUnion v ∪ T.biUnion u := by
    ext e
    simp only [mem_biUnion,mem_union,mem_disjSum]
    constructor
    · rintro ⟨_,(⟨i,hi,rfl⟩ | ⟨_,(⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩),rfl⟩),he⟩
      · exact Or.inl (Or.inl ⟨i,hi,he⟩)
      · exact Or.inl (Or.inr ⟨i,hi,he⟩)
      · exact Or.inr ⟨i,hi,he⟩
    · rintro ((⟨i,hi,he⟩ | ⟨i,hi,he⟩) | ⟨i,hi,he⟩)
      · exact ⟨_,Or.inl ⟨i,hi,rfl⟩,he⟩
      · exact ⟨_,Or.inr ⟨_,Or.inl ⟨i,hi,rfl⟩,rfl⟩,he⟩
      · exact ⟨_,Or.inr ⟨_,Or.inr ⟨i,hi,rfl⟩,rfl⟩,he⟩
  have hloc (i : ℕ) (hi : i ∈ range n) :
      ∃ F, IsDecomposition H types ((part i).biUnion E) F := by
    obtain ⟨F,hF⟩ := hcell i hi (s i) (!(x i)) (x (i+1))
      (fun a => decide_eq_true_eq.mp a) (fun eq => eq.symm ▸ rfl) (fun eq => eq.symm ▸ hx)
      (even_cell (s i) (x i))
    rw [hpart i hi,hflatten,union_biUnion,singleton_biUnion]
    refine ⟨F,?_⟩
    cases ha : s i <;> cases hb : !(x i) <;> cases hd : x (i+1) <;>
      simpa [ha,hb,hd,union_assoc,union_comm,union_left_comm] using hF
  choose g hg using hloc
  let F (i : ℕ) := if hi : i ∈ range n then g i hi else ∅
  have hrows (i : ℕ) (hi : i ∈ range n) :
      IsDecomposition H types ((part i).biUnion E) (F i) := by
    rw [show F i = g i hi from dite_eq_left hi]
    exact hg i hi
  have hsep : (↑(range n) : Set ℕ).PairwiseDisjoint (fun i => (part i).biUnion E) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e hei hej
    obtain ⟨a,ha,hea⟩ := mem_biUnion.mp hei
    obtain ⟨b,hb,heb⟩ := mem_biUnion.mp hej
    obtain ⟨ha,hai⟩ := mem_filter.mp ha
    obtain ⟨hb,hbj⟩ := mem_filter.mp hb
    exact Finset.disjoint_left.mp (hdis ha hb (fun eq => hij (hai.symm.trans (eq ▸ hbj)))) hea heb
  have htot : (range n).biUnion (fun i => (part i).biUnion E) = P.biUnion E := by
    ext e
    simp only [mem_biUnion,part,mem_filter]
    refine ⟨?_,?_⟩
    · rintro ⟨i,hi,k,⟨hk,_⟩,he⟩
      exact ⟨k,hk,he⟩
    · rintro ⟨k,hk,he⟩
      exact ⟨owner k,howner k hk,k,⟨hk,rfl⟩,he⟩
  have hglobal := isDecomposition_biUnion (range n) _ F hrows hsep
  rw [htot,hflatten] at hglobal
  exact ⟨_,hglobal⟩

end
end DLP.Round14

#print axioms DLP.Round14.bank_physical_mode
