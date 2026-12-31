module

public import R11PhysicalReserveCover
public import R10PhysicalReadback
public import R14AbsorberComposition

@[expose] public section

namespace DLP.Round11
open Finset TypedTriangle

noncomputable section
open Classical

set_option maxHeartbeats 1800000 in
/-- Complete a physical prefix from an LLL reserve cover and an
absorber for the compatible leftover. Pass the used decomposition to
the absorber interface so it can apply signed lattice subtraction. -/
theorem complete_prefix_with_reserve {V A : Type*} [Fintype V] [Nonempty V]
    (H : Host V A) (types : Set (Multiset A))
    (F X J L : Finset (Sym2 V)) (pre : Finset (Finset V))
    (hLF : L ⊆ F) (hXF : Disjoint X F) (hJF : Disjoint J F) (hJX : Disjoint J X)
    (hpre : IsDecomposition H types (F \ L) pre)
    (u v : Sym2 V → V) (hlabel : ∀ e ∈ L, s(u e,v e) = e) (hne : ∀ e ∈ L, u e ≠ v e)
    (candidate : Sym2 V → Finset V) (D K : ℕ) (hK : 0 < K) (hKD : 32*D ≤ K)
    (hdeg : ∀ a : V, (L.filter (fun f => a ∈ f)).card ≤ D)
    (hcand : ∀ f ∈ L, K ≤ (candidate f).card)
    (hside : ∀ f ∈ L, ∀ z ∈ candidate f,
      z ≠ u f ∧ z ≠ v f ∧ reserveSides (u f) (v f) z ⊆ X ∧ IsAllowed H types ({u f,v f,z} : Finset V))
    (habsorb : ∀ R ⊆ X, ∀ U, IsDecomposition H types (F ∪ R) U →
      ∃ tail, IsDecomposition H types (J ∪ (X \ R)) tail) :
    ∃ all, IsDecomposition H types (F ∪ X ∪ J) all ∧
      (all.image triEdges).filter (· ⊆ F) = pre.image triEdges := by
  obtain ⟨R,hRX,cover,hcover,houtside⟩ := physical_reserve_cover_lll H types X L
    (hXF.mono_right hLF) u v hlabel hne candidate D K hK hKD hdeg hcand hside
  have hdis : Disjoint (F \ L) (L ∪ R) := disjoint_union_right.mpr
    ⟨sdiff_disjoint, hXF.symm.mono sdiff_subset hRX⟩
  have hun : (F \ L) ∪ (L ∪ R) = F ∪ R := by rw [← union_assoc,sdiff_union_of_subset hLF]
  have hused : IsDecomposition H types (F ∪ R) (pre ∪ cover) := hun ▸ hpre.union hcover hdis
  obtain ⟨tail,htail⟩ := habsorb R hRX _ hused
  have htaildis : Disjoint (J ∪ (X \ R)) F := disjoint_union_left.mpr
    ⟨hJF,hXF.mono_left sdiff_subset⟩
  have hrest : Disjoint (F ∪ R) (J ∪ (X \ R)) := disjoint_union_left.mpr
    ⟨htaildis.symm,disjoint_union_right.mpr ⟨hJX.symm.mono_left hRX,sdiff_disjoint.symm⟩⟩
  have hall : (F ∪ R) ∪ (J ∪ (X \ R)) = F ∪ X ∪ J := by
    ext e
    simp only [mem_union,mem_sdiff]
    by_cases h : e ∈ R
    · simp [h,hRX h]
    · simp [h,or_assoc,or_comm]
  refine ⟨pre ∪ cover ∪ tail, hall ▸ hused.union htail hrest, ?_⟩
  apply R10.physical_prefix_readback F (J ∪ (X \ R)) pre cover tail _ _ htail htaildis
  · intro T hT e he
    have h := hpre.2.2 ▸ mem_biUnion.mpr ⟨T,hT,he⟩
    exact (mem_sdiff.mp h).1
  · intro T hT
    obtain ⟨e,he,hX⟩ := houtside T hT
    exact ⟨e,he,fun h => (Finset.disjoint_left.mp hXF) hX h⟩

end
end DLP.Round11

#print axioms DLP.Round11.complete_prefix_with_reserve
