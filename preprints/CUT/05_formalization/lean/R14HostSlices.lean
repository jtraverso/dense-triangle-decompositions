module

public import DLP.LocalCounts
public import R14Slices

@[expose] public section

namespace DLP.Round14

open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Witnesses of the ordered pair gadget, with both roots held fixed. -/
noncomputable def pairWitnesses (C : Complex V) (a b c y z : V) : Finset V :=
  (univ \ {a,b,c,y,z}).filter fun x =>
    C.Tri x b z ∧ C.Tri x y c ∧ C.Tri a b z ∧ C.Tri a y c ∧
    C.Tri x b c ∧ C.Tri x y z

theorem pairWitnesses_swap_roots (C : Complex V) (a b c y z : V) :
    pairWitnesses C a b c y z = pairWitnesses C a y z b c := by
  ext x
  simp only [pairWitnesses,mem_filter,mem_sdiff,mem_univ,true_and,mem_insert,mem_singleton]
  tauto

theorem common_four_card_lower (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1 - d₁) * C.order ≤ C.degree u) (a b c d : V) :
    (1 - 4 * d₁) * C.order ≤
      ((((C.nbrs a ∩ C.nbrs b) ∩ (C.nbrs c ∩ C.nbrs d)).card : ℝ)) := by
  have h₁ := card_inter_lower (C.nbrs a) (C.nbrs b)
  have h₂ := card_inter_lower (C.nbrs c) (C.nbrs d)
  have h₃ := card_inter_lower (C.nbrs a ∩ C.nbrs b) (C.nbrs c ∩ C.nbrs d)
  have ha := hdegree a
  have hb := hdegree b
  have hc := hdegree c
  have hd := hdegree d
  dsimp [Complex.degree, Complex.order] at ha hb hc hd ⊢
  linarith

/-- The two fresh common neighbours used for the incident-edge relation of R15. -/
theorem incident_edge_placements (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1 - d₁) * C.order ≤ C.degree u) (S : Finset V)
    (hspace : (S.card : ℝ) < (1 - 4 * d₁) * C.order) (u v w : V) :
    ∃ x y, x ∉ S ∧ y ∉ S ∧ C.graph.Adj x y ∧
      (C.graph.Adj u x ∧ C.graph.Adj v x ∧ C.graph.Adj w x) ∧
      (C.graph.Adj u y ∧ C.graph.Adj v y ∧ C.graph.Adj w y) := by
  let A := (C.nbrs u ∩ C.nbrs v) ∩ C.nbrs w
  have hA : (1 - 4 * d₁) * C.order ≤ A.card := by
    simpa only [A, inter_self] using common_four_card_lower C hdegree u v w w
  have hApos : (0 : ℝ) < (A \ S).card := by
    linarith [card_sdiff_lower A S]
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A \ S).card by exact_mod_cast hApos)
  let B := (C.nbrs u ∩ C.nbrs v) ∩ (C.nbrs w ∩ C.nbrs x)
  have hB : (1 - 4 * d₁) * C.order ≤ B.card := common_four_card_lower C hdegree u v w x
  have hBpos : (0 : ℝ) < (B \ S).card := by
    linarith [card_sdiff_lower B S]
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (B \ S).card by exact_mod_cast hBpos)
  obtain ⟨hxA, hxS⟩ := mem_sdiff.mp hx
  obtain ⟨hyB, hyS⟩ := mem_sdiff.mp hy
  have hax : (C.graph.Adj u x ∧ C.graph.Adj v x) ∧ C.graph.Adj w x := by
    simpa only [A, mem_inter, C.mem_nbrs] using hxA
  have hay : (C.graph.Adj u y ∧ C.graph.Adj v y) ∧ C.graph.Adj w y ∧ C.graph.Adj x y := by
    simpa only [B, mem_inter, C.mem_nbrs] using hyB
  exact ⟨x, y, hxS, hyS, hay.2.2, ⟨hax.1.1, hax.1.2, hax.2⟩,
    ⟨hay.1.1, hay.1.2, hay.2.1⟩⟩

/-- The three extension constraints for `z` use four graph neighbourhoods
and three missing-face sets, all in the original complex. -/
theorem partner_row_card (C : Complex V) {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {a b c x y : V} (hab : C.graph.Adj a b) (hxy : C.graph.Adj x y)
    (hxb : C.graph.Adj x b) :
    (1 - 4 * d₁ - 3 * d₂) * C.order - 5 ≤
      (((C.link a b ∩ C.link x y ∩ C.link x b) \ {a, b, c, x, y}).card : ℝ) := by
  let N := (C.nbrs a ∩ C.nbrs b) ∩ (C.nbrs x ∩ C.nbrs y)
  let M := C.missing a b ∪ C.missing x y ∪ C.missing x b
  let A : Finset V := {a, b, c, x, y}
  have hN : (1 - 4 * d₁) * C.order ≤ (N.card : ℝ) := common_four_card_lower C hd.degree a b x y
  have hM : (M.card : ℝ) ≤ 3 * d₂ * C.order := by
    have h₁ : ((C.missing a b ∪ C.missing x y).card : ℝ) ≤
        (C.missing a b).card + (C.missing x y).card := by exact_mod_cast card_union_le _ _
    have h₂ : (M.card : ℝ) ≤ (C.missing a b ∪ C.missing x y).card +
        (C.missing x b).card := by exact_mod_cast card_union_le _ _
    linarith [hd.missing a b hab, hd.missing x y hxy, hd.missing x b hxb]
  have hA : (A.card : ℝ) ≤ 5 := by
    have h : A.card ≤ 5 := by
      dsimp [A]
      calc
        _ ≤ ({b, c, x, y} : Finset V).card + 1 := card_insert_le _ _
        _ ≤ ({c, x, y} : Finset V).card + 2 := by have := card_insert_le b ({c, x, y} : Finset V); omega
        _ ≤ ({x, y} : Finset V).card + 3 := by have := card_insert_le c ({x, y} : Finset V); omega
        _ ≤ ({y} : Finset V).card + 4 := by have := card_insert_le x ({y} : Finset V); omega
        _ = 5 := by simp
    exact_mod_cast h
  have hsub : (N \ M) \ A ⊆ (C.link a b ∩ C.link x y ∩ C.link x b) \ A := by
    intro z hz
    obtain ⟨hzN, hnotM⟩ := mem_sdiff.mp (mem_sdiff.mp hz).1
    have hadj : (C.graph.Adj a z ∧ C.graph.Adj b z) ∧
        C.graph.Adj x z ∧ C.graph.Adj y z := by
      simpa only [N, mem_inter, C.mem_nbrs] using hzN
    have hnot : (¬ z ∈ C.missing a b ∧ ¬ z ∈ C.missing x y) ∧
        ¬ z ∈ C.missing x b := by simpa only [M, mem_union, not_or] using hnotM
    have link_of_common {u v : V} (hu : C.graph.Adj u z) (hv : C.graph.Adj v z)
        (hm : ¬ z ∈ C.missing u v) : z ∈ C.link u v := by
      by_contra hl
      exact hm (mem_sdiff.mpr ⟨C.mem_common.mpr ⟨hu, hv⟩, hl⟩)
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr
      ⟨link_of_common hadj.1.1 hadj.1.2 hnot.1.1,
        link_of_common hadj.2.1 hadj.2.2 hnot.1.2⟩,
        link_of_common hadj.2.1 hadj.1.2 hnot.2⟩, (mem_sdiff.mp hz).2⟩
  have hcard : ((((N \ M) \ A).card : ℝ)) ≤
      (((C.link a b ∩ C.link x y ∩ C.link x b) \ A).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  linarith [card_sdiff_lower N M, card_sdiff_lower (N \ M) A]

set_option maxHeartbeats 800000 in
/-- A fixed orientation of the robust partner slice. The face `acy` is fixed,
two further faces constrain `x`, and three constrain `z`. -/
theorem host_robust_slice (C : Complex V) {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    (h₂ : 0 ≤ d₂) (hreg : 637*d₁ + 500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) {a b c y : V} (hab : C.graph.Adj a b)
    (hbc : C.graph.Adj b c) (hy : y ∈ C.link a c) :
    (1 - 4*d₁ - 3*d₂ - 1/100) * C.order ≤
      (((univ \ {a, b, c, y}).filter fun z => C.order / 10000 ≤
        (((C.link b c ∩ C.link y c) \ {a, b, c, y}).filter fun x =>
          z ≠ x ∧ C.Tri a b z ∧ C.Tri x y z ∧ C.Tri x b z).card).card : ℝ) := by
  classical
  let X := (C.link b c ∩ C.link y c) \ {a, b, c, y}
  let Z : Finset V := univ \ {a, b, c, y}
  let r (x z : V) := z ≠ x ∧ C.Tri a b z ∧ C.Tri x y z ∧ C.Tri x b z
  have hyc := (C.tri_adj (C.mem_link.mp hy)).2.2.symm
  have hA : (({a, b, c, y} : Finset V).card : ℝ) ≤ 4 := by
    have h : ({a, b, c, y} : Finset V).card ≤ 4 := by
      have ha := card_insert_le a ({b, c, y} : Finset V)
      have hb := card_insert_le b ({c, y} : Finset V)
      have hc := card_insert_le c ({y} : Finset V)
      rw [card_singleton] at hc
      omega
    exact_mod_cast h
  have hX : (9 / 100 : ℝ) * C.order ≤ X.card := by
    have hc : (11 / 20 : ℝ) ≤ 1 - 2*d₁ - d₂ := by linarith
    have hb := C.link_card_lower hd hbc
    have hy' := C.link_card_lower hd hyc
    have hi := card_inter_lower (C.link b c) (C.link y c)
    change (_ : ℝ) + _ - C.order ≤ _ at hi
    have hs := card_sdiff_lower (C.link b c ∩ C.link y c) {a, b, c, y}
    change (_ : ℝ) - _ ≤ (X.card : ℝ) at hs
    linarith [mul_le_mul_of_nonneg_right hc C.order_nonneg]
  have hZ : (Z.card : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast card_le_univ Z
  have hrows x (hx : x ∈ X) : (1 - 4*d₁ - 3*d₂) * C.order - 5 ≤
      ((Z.filter (r x)).card : ℝ) := by
    obtain ⟨hbcx, hycx⟩ := mem_inter.mp (mem_sdiff.mp hx).1
    have hxb := (C.tri_adj (C.mem_link.mp hbcx)).2.1.symm
    have hxy := (C.tri_adj (C.mem_link.mp hycx)).2.1.symm
    have heq : Z.filter (r x) = (C.link a b ∩ C.link x y ∩ C.link x b) \ {a,b,c,x,y} := by
      ext z
      simp only [Z, r, mem_filter, mem_sdiff, mem_univ, true_and, mem_insert,
        mem_singleton, mem_inter, C.mem_link]
      tauto
    rw [heq]
    exact partner_row_card C hd hab hxy hxb
  exact robust_slice_card r hn hX hZ hrows

/-- The robust slice counted in the local estimates uses the same
physical witness set as the symmetric pair relation. -/
theorem host_pair_witness_slice (C : Complex V) {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    (h₂ : 0 ≤ d₂) (hreg : 637*d₁ + 500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) {a b c y : V} (hab : C.graph.Adj a b)
    (hbc : C.graph.Adj b c) (hy : y ∈ C.link a c) :
    (1 - 4*d₁ - 3*d₂ - 1/100) * C.order ≤
      (((univ \ {a,b,c,y}).filter fun z =>
        C.order/10000 ≤ (pairWitnesses C a b c y z).card).card : ℝ) := by
  have hy' : C.Tri a y c := by
    have h := C.mem_link.mp hy
    unfold Complex.Tri at h ⊢
    rwa [show ({a,y,c} : Finset V) = {a,c,y} from by
      ext x
      simp only [mem_insert,mem_singleton]
      tauto]
  have hperm (u v w : V) : C.Tri u v w ↔ C.Tri w u v := by
    unfold Complex.Tri
    have h : ({u,v,w} : Finset V) = {w,u,v} := by
      ext q
      simp only [mem_insert,mem_singleton]
      tauto
    rw [h]
  have heq (z : V) :
      (((C.link b c ∩ C.link y c) \ {a,b,c,y}).filter fun x =>
        z ≠ x ∧ C.Tri a b z ∧ C.Tri x y z ∧ C.Tri x b z) =
        pairWitnesses C a b c y z := by
    ext x
    simp only [pairWitnesses,mem_filter,mem_sdiff,mem_inter,mem_univ,true_and,
      mem_insert,mem_singleton,C.mem_link,hperm b c x,hperm y c x]
    constructor
    · intro hx
      have hz : x ≠ z := Ne.symm hx.2.1
      tauto
    · intro hx
      have hz : x ≠ z := fun h => hx.1 (Or.inr (Or.inr (Or.inr (Or.inr h))))
      have hz' := Ne.symm hz
      tauto
  simpa only [heq] using host_robust_slice C hd h₂ hreg hn hab hbc hy

end DLP.Round14

#print axioms DLP.Round14.partner_row_card
#print axioms DLP.Round14.host_robust_slice
#print axioms DLP.Round14.common_four_card_lower
#print axioms DLP.Round14.incident_edge_placements
#print axioms DLP.Round14.pairWitnesses_swap_roots
#print axioms DLP.Round14.host_pair_witness_slice
