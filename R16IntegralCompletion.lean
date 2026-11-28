module

public import RequestProject.TypedTriangle.Absorb

@[expose] public section

namespace DLP.Round16
open Finset TypedTriangle

noncomputable section
open Classical

/-- The terminal absorber is used on the unused reserve, after the
selected cover and the basal absorber have been subtracted in the
integer lattice of the original host. -/
theorem integral_completion {V I : Type*} [Fintype V]
    (H : Host V I) (types : Set (Multiset I)) (X A Y : Finset (Sym2 V))
    (hX : X ⊆ edges H) (hA : A ⊆ edges H) (hXA : Disjoint X A) (hYX : Y ⊆ X)
    {used : Finset (Finset V)}
    (hused : IsDecomposition H types ((edges H \ (X ∪ A)) ∪ Y) used)
    (habsorb : ∀ R ⊆ X, IsPhysical H types R →
      ∃ tail, IsDecomposition H types (A ∪ R) tail) :
    (∃ D, IsDecomposition H types (edges H) D) ↔ IsPhysical H types (edges H) := by
  constructor
  · rintro ⟨D,hD⟩
    exact isPhysical_of_isDecomposition hD
  · intro hfull
    obtain ⟨basal,hbasal⟩ := habsorb ∅ (empty_subset _) (isPhysical_empty H types)
    rw [union_empty] at hbasal
    let B := (edges H \ (X ∪ A)) ∪ Y
    have hB : B ⊆ edges H := union_subset sdiff_subset (hYX.trans hX)
    have hBA : Disjoint B A := disjoint_union_left.mpr
      ⟨sdiff_disjoint.mono_right subset_union_right,hXA.mono_left hYX⟩
    have hpaid := hused.union hbasal hBA
    have hrem : edges H \ (B ∪ A) = X \ Y := by
      ext e
      simp only [B,mem_sdiff,mem_union]
      constructor
      · rintro ⟨he,hn⟩
        have hna : e ∉ A := fun ha => hn (Or.inr ha)
        have hny : e ∉ Y := fun hy => hn (Or.inl (Or.inr hy))
        have hx : e ∈ X := by
          by_contra hx
          exact hn (Or.inl (Or.inl ⟨he,fun h => h.elim hx hna⟩))
        exact ⟨hx,hny⟩
      · rintro ⟨hx,hny⟩
        exact ⟨hX hx,fun h => h.elim (fun hz => hz.elim (fun hk => hk.2 (Or.inl hx)) hny)
          (Finset.disjoint_left.mp hXA hx)⟩
    have hres : IsPhysical H types (X \ Y) := hrem ▸
      isPhysical_sdiff_of_decomposition hfull hpaid (union_subset hB hA)
    obtain ⟨tail,htail⟩ := habsorb (X \ Y) sdiff_subset hres
    have hsep : Disjoint B (A ∪ (X \ Y)) := disjoint_union_right.mpr ⟨hBA,
      disjoint_union_left.mpr ⟨sdiff_disjoint.mono_right (sdiff_subset.trans subset_union_left),sdiff_disjoint.symm⟩⟩
    have hun : B ∪ (A ∪ (X \ Y)) = edges H := by
      rw [← union_assoc,← hrem,union_comm (B ∪ A),sdiff_union_of_subset (union_subset hB hA)]
    exact ⟨used ∪ tail,hun ▸ hused.union htail hsep⟩

end
end DLP.Round16

#print axioms DLP.Round16.integral_completion
