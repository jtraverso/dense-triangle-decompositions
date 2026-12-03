module

public import R11ReserveCoverLLL
public import RequestProject.TypedTriangle.Packing

@[expose] public section

namespace DLP.Round11
open Finset TypedTriangle

noncomputable section
open Classical

private theorem tri_edges_reserve {V : Type*} {u v z : V} (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    triEdges ({u,v,z} : Finset V) = {s(u,v)} ∪ reserveSides u v z := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_triEdges,mem_insert,mem_singleton,mem_union,reserveSides,Sym2.eq_iff]
    aesop

set_option maxHeartbeats 1800000 in
/-- Convert conflict-free apex choices into a physical decomposition.
Every emitted triangle meets the reserve. -/
theorem physical_reserve_cover_of_apices {V A : Type*}
    (H : Host V A) (types : Set (Multiset A)) (X L : Finset (Sym2 V)) (hXL : Disjoint X L)
    (u v : Sym2 V → V) (hlabel : ∀ e ∈ L, s(u e,v e) = e) (hne : ∀ e ∈ L, u e ≠ v e)
    (candidate : Sym2 V → Finset V)
    (hside : ∀ f ∈ L, ∀ z ∈ candidate f,
      z ≠ u f ∧ z ≠ v f ∧ reserveSides (u f) (v f) z ⊆ X ∧ IsAllowed H types ({u f,v f,z} : Finset V))
    (z : (↥L) → V) (hz : ∀ f, z f ∈ candidate f.val)
    (hdis : ∀ f g, f ≠ g → Disjoint (reserveSides (u f.val) (v f.val) (z f))
      (reserveSides (u g.val) (v g.val) (z g))) :
    ∃ R ⊆ X, ∃ F, IsDecomposition H types (L ∪ R) F ∧
      (∀ T ∈ F, ∃ e ∈ triEdges T, e ∈ X) := by
  let sides (f : ↥L) := reserveSides (u f.val) (v f.val) (z f)
  let face (f : ↥L) : Finset V := {u f.val,v f.val,z f}
  let B (f : ↥L) : Finset (Sym2 V) := {f.val} ∪ sides f
  let R := (univ : Finset (↥L)).biUnion sides
  have hX (f : ↥L) : sides f ⊆ X := (hside f.val f.property (z f) (hz f)).2.2.1
  have hface (f : ↥L) : triEdges (face f) = B f := by
    have hh := hside f.val f.property (z f) (hz f)
    simpa only [face,B,sides,hlabel f.val f.property] using tri_edges_reserve (hne f.val f.property) hh.1 hh.2.1
  have hmode (f : ↥L) : IsDecomposition H types (B f) {face f} := by
    refine ⟨?_,?_,by simpa using hface f⟩
    · intro T hT
      obtain rfl := mem_singleton.mp hT
      exact (hside f.val f.property (z f) (hz f)).2.2.2
    · simp
  have hB (f g : ↥L) (hne : f ≠ g) : Disjoint (B f) (B g) := by
    have hh (f g : ↥L) : Disjoint ({f.val} : Finset (Sym2 V)) (sides g) :=
      hXL.symm.mono (singleton_subset_iff.mpr f.property) (hX g)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨by simpa using (show f.val ≠ g.val from fun h => hne (Subtype.ext h)),hh f g⟩,
      disjoint_union_right.mpr ⟨(hh g f).symm,hdis f g hne⟩⟩
  have hun : univ.biUnion B = L ∪ R := by
    ext e
    simp only [B,R,mem_biUnion,mem_union,mem_univ,true_and,mem_singleton]
    exact ⟨fun ⟨f,h⟩ => h.elim (fun he => Or.inl (he.symm ▸ f.property)) (fun he => Or.inr ⟨f,he⟩),
      fun h => h.elim (fun he => ⟨⟨e,he⟩,Or.inl rfl⟩) (fun ⟨f,he⟩ => ⟨f,Or.inr he⟩)⟩
  refine ⟨R,?_,univ.biUnion (fun f : ↥L => {face f}),?_,?_⟩
  · intro e he
    obtain ⟨f,_,he⟩ := mem_biUnion.mp he
    exact hX f he
  · rw [← hun]
    exact isDecomposition_biUnion univ B _ (fun f _ => hmode f) (fun f _ g _ h => hB f g h)
  · intro T hT
    obtain ⟨f,_,hT⟩ := mem_biUnion.mp hT
    obtain rfl := mem_singleton.mp hT
    let e := s(u f.val,z f)
    have he : e ∈ sides f := by simp [e,sides,reserveSides]
    exact ⟨e,by rw [hface]; exact mem_union_right _ he,hX f he⟩

/-- The power-scale cover uses the LLL to select the apices. -/
theorem physical_reserve_cover_lll {V A : Type*} [Fintype V] [Nonempty V]
    (H : Host V A) (types : Set (Multiset A)) (X L : Finset (Sym2 V)) (hXL : Disjoint X L)
    (u v : Sym2 V → V) (hlabel : ∀ e ∈ L, s(u e,v e) = e) (hne : ∀ e ∈ L, u e ≠ v e)
    (candidate : Sym2 V → Finset V) (D K : ℕ) (hK : 0 < K) (hKD : 32*D ≤ K)
    (hdeg : ∀ a : V, (L.filter (fun f => a ∈ f)).card ≤ D)
    (hcand : ∀ f ∈ L, K ≤ (candidate f).card)
    (hside : ∀ f ∈ L, ∀ z ∈ candidate f,
      z ≠ u f ∧ z ≠ v f ∧ reserveSides (u f) (v f) z ⊆ X ∧ IsAllowed H types ({u f,v f,z} : Finset V)) :
    ∃ R ⊆ X, ∃ F, IsDecomposition H types (L ∪ R) F ∧
      (∀ T ∈ F, ∃ e ∈ triEdges T, e ∈ X) := by
  obtain ⟨z,hz,hdis⟩ := reserve_cover_lll X L hXL u v hlabel candidate D K hK hKD hdeg hcand
    (fun f hf w hw => let h := hside f hf w hw; ⟨h.1,h.2.1,h.2.2.1⟩)
  exact physical_reserve_cover_of_apices H types X L hXL u v hlabel hne candidate hside z hz hdis

end
end DLP.Round11

#print axioms DLP.Round11.physical_reserve_cover_lll
#print axioms DLP.Round11.physical_reserve_cover_of_apices
