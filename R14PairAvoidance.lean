module

public import R14HostSlices
public import R14PairPlacement
public import RequestProject.TypedTriangle.Absorb

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A robust pair witness avoids the cap and the four forbidden
neighbourhoods at a cost of at most the cap size plus four degrees. -/
theorem choose_pair_witness_avoiding (C : Complex V) (D : SimpleGraph V)
    [DecidableRel D.Adj] (S : Finset V) {a b c y z : V} {d : ℕ}
    (hD : ∀ v, (D.neighborFinset v).card ≤ d)
    (hbudget : S.card+4*d < (pairWitnesses C a b c y z).card) :
    ∃ x ∈ pairWitnesses C a b c y z, x ∉ S ∧
      ¬D.Adj b x ∧ ¬D.Adj c x ∧ ¬D.Adj y x ∧ ¬D.Adj z x := by
  let F₁ := S ∪ D.neighborFinset b
  let F₂ := F₁ ∪ D.neighborFinset c
  let F₃ := F₂ ∪ D.neighborFinset y
  let F := F₃ ∪ D.neighborFinset z
  have h₁ : F₁.card ≤ S.card+d := (card_union_le _ _).trans (Nat.add_le_add_left (hD b) _)
  have h₂ : F₂.card ≤ F₁.card+d := (card_union_le _ _).trans (Nat.add_le_add_left (hD c) _)
  have h₃ : F₃.card ≤ F₂.card+d := (card_union_le _ _).trans (Nat.add_le_add_left (hD y) _)
  have h₄ : F.card ≤ F₃.card+d := (card_union_le _ _).trans (Nat.add_le_add_left (hD z) _)
  have h : F.card < (pairWitnesses C a b c y z).card := by omega
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨x,hx,?_⟩
  simp only [F,F₃,F₂,F₁,mem_union,mem_neighborFinset] at hn
  tauto

/-- Transport an actual slice witness to the verified physical pair
gadget. Distinctness supplies the embedding of its six vertices. -/
theorem physical_pair_gadget_of_witness_explicit (C : Complex V) {a b c x y z : V}
    (hx : x ∈ pairWitnesses C a b c y z) (hd : [a,b,c,x,y,z].Nodup) :
    (pairPrivateEdges b c x y z).card = 6 ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C)
        (pairPrivateEdges b c x y z) (triEdges {a,b,c} ∪ triEdges {a,y,z}) := by
  classical
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := (mem_filter.mp hx).2
  let ι : Fin 6 ↪ V := ⟨[a,b,c,x,y,z].get,hd.injective_get⟩
  have h0 : ι 0 = a := rfl
  have h1 : ι 1 = b := rfl
  have h2 : ι 2 = c := rfl
  have h3 : ι 3 = x := rfl
  have h4 : ι 4 = y := rfl
  have h5 : ι 5 = z := rfl
  obtain ⟨J,hJ,hcard,hdisj,hOff,⟨P,hP⟩⟩ := pair_gadget_placement_explicit C ι h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h0,h1,h2,h3,h4,h5] at hJ hdisj hP
  subst J
  refine ⟨hcard,hdisj,hOff,⟨P,hP.1,hP.2.1,?_⟩⟩
  rw [hP.2.2]
  ext e
  simp only [mem_union]

theorem physical_pair_gadget_of_witness (C : Complex V) {a b c x y z : V}
    (hx : x ∈ pairWitnesses C a b c y z) (hd : [a,b,c,x,y,z].Nodup) :
    ∃ J : Finset (Sym2 V), J.card = 6 ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J
        (triEdges {a,b,c} ∪ triEdges {a,y,z}) :=
  ⟨_,physical_pair_gadget_of_witness_explicit C hx hd⟩

/-- Once the two cross edges avoid the protected graph, a robust witness
can be placed so that all six private edges avoid it. -/
theorem pair_gadget_avoiding_explicit (C : Complex V) (D : SimpleGraph V) [DecidableRel D.Adj]
    (S : Finset V) {a b c y z : V} {d : ℕ}
    (hD : ∀ v, (D.neighborFinset v).card ≤ d)
    (hbudget : S.card+4*d < (pairWitnesses C a b c y z).card)
    (hroots : [a,b,c,y,z].Nodup) (hbz : ¬D.Adj b z) (hcy : ¬D.Adj c y) :
    ∃ x ∈ pairWitnesses C a b c y z, x ∉ S ∧ (pairPrivateEdges b c x y z).card = 6 ∧
      Disjoint (pairPrivateEdges b c x y z) D.edgeFinset ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (pairPrivateEdges b c x y z)
        (triEdges {a,b,c} ∪ triEdges {a,y,z}) := by
  classical
  obtain ⟨x,hx,hxS,hbx,hcx,hyx,hzx⟩ := choose_pair_witness_avoiding C D S hD hbudget
  have hxr := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hxn : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ y ∧ x ≠ z := by simpa using hxr
  have hd : [a,b,c,x,y,z].Nodup := by
    obtain ⟨ha,hb,hc,hy,hz⟩ := hxn
    have ha' := ha.symm
    have hb' := hb.symm
    have hc' := hc.symm
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true] at hroots ⊢
    tauto
  obtain ⟨hcard,habs⟩ := physical_pair_gadget_of_witness_explicit C hx hd
  refine ⟨x,hx,hxS,hcard,disjoint_left.mpr ?_,habs⟩
  intro e he
  simp only [pairPrivateEdges,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun he => hbx (mem_edgeFinset.mp he).symm
  · exact fun he => hcx (mem_edgeFinset.mp he).symm
  · exact fun he => hyx (mem_edgeFinset.mp he).symm
  · exact fun he => hzx (mem_edgeFinset.mp he).symm
  · exact fun he => hbz (mem_edgeFinset.mp he)
  · exact fun he => hcy (mem_edgeFinset.mp he)

theorem pair_gadget_avoiding (C : Complex V) (D : SimpleGraph V) [DecidableRel D.Adj]
    (S : Finset V) {a b c y z : V} {d : ℕ}
    (hD : ∀ v, (D.neighborFinset v).card ≤ d)
    (hbudget : S.card+4*d < (pairWitnesses C a b c y z).card)
    (hroots : [a,b,c,y,z].Nodup) (hbz : ¬D.Adj b z) (hcy : ¬D.Adj c y) :
    ∃ J : Finset (Sym2 V), J.card = 6 ∧ Disjoint J D.edgeFinset ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J
        (triEdges {a,b,c} ∪ triEdges {a,y,z}) := by
  obtain ⟨x,_,_,hx⟩ := pair_gadget_avoiding_explicit C D S hD hbudget hroots hbz hcy
  exact ⟨pairPrivateEdges b c x y z,hx⟩

end DLP.Round14

#print axioms DLP.Round14.choose_pair_witness_avoiding
#print axioms DLP.Round14.physical_pair_gadget_of_witness
#print axioms DLP.Round14.physical_pair_gadget_of_witness_explicit
#print axioms DLP.Round14.pair_gadget_avoiding
#print axioms DLP.Round14.pair_gadget_avoiding_explicit
