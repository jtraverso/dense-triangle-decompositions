module

public import RequestProject.TypedTriangle.Lattice

@[expose] public section

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V]

/-- An integer lattice witness supplies a real family with the same
physical incidence. The coefficients can be signed. -/
theorem reserve_real_load_of_lattice (G : Host V I) (F : Set (Multiset I))
    {b : Sym2 V → ℤ} (hb : b ∈ lattice G F) :
    ∃ g : Finset V → ℝ, ∀ e,
      (∑ T ∈ (allowed G F).filter (fun T => e ∈ triEdges T), g T) = (b e : ℝ) := by
  unfold lattice at hb
  refine Submodule.span_induction
    (p := fun b _ => ∃ g : Finset V → ℝ, ∀ e,
      (∑ T ∈ (allowed G F).filter (fun T => e ∈ triEdges T), g T) = (b e : ℝ))
    ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨T,hT,rfl⟩
    have hT' : IsAllowed G F T := hT
    refine ⟨fun S => if S = T then 1 else 0, ?_⟩
    intro e
    by_cases he : e ∈ triEdges T <;> simp [allowed,hT',ind,he]
  · exact ⟨fun _ => 0, by simp⟩
  · intro b d _ _ hb hd
    obtain ⟨g,hg⟩ := hb
    obtain ⟨w,hw⟩ := hd
    refine ⟨fun T => g T + w T, ?_⟩
    intro e
    simp [sum_add_distrib,hg,hw]
  · intro k b _ hb
    obtain ⟨g,hg⟩ := hb
    refine ⟨fun T => (k : ℝ) * g T, ?_⟩
    intro e
    rw [← mul_sum,hg]
    simp [zsmul_eq_mul]

/-- Subtracting the initial weights on the reserve from its physical
unit demand produces a residual in the real incidence image of the
full host. -/
theorem reserve_initial_residual_real_span {G H : Host V I} {F : Set (Multiset I)}
    (hSub : H.G ≤ G.G) (hLab : H.lab = G.lab) (hp : IsPhysical G F (edges H))
    (w : Finset V → ℝ) :
    ∃ g : Finset V → ℝ, ∀ e,
      (∑ T ∈ (allowed G F).filter (fun T => e ∈ triEdges T), g T) =
        if e ∈ H.G.edgeSet then
          1 - ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T else 0 := by
  obtain ⟨g,hg⟩ := reserve_real_load_of_lattice G F hp
  refine ⟨fun T => g T - if IsAllowed H F T then w T else 0, ?_⟩
  intro e
  have hExtension :
      (∑ T ∈ (allowed G F).filter (fun T => e ∈ triEdges T),
        if IsAllowed H F T then w T else 0) =
      ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T := by
    rw [← sum_filter]
    congr 1
    ext T
    simp only [mem_filter, allowed, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨isAllowed_mono hSub hLab h.1,h.2⟩,h.1⟩⟩
  rw [sum_sub_distrib,hg,hExtension]
  by_cases he : e ∈ H.G.edgeSet
  · simp [ind,edges,he]
  · have hz : (∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T) = 0 := by
      apply sum_eq_zero
      intro T hT
      obtain ⟨hA,hE⟩ := mem_filter.mp hT
      exact (he ((mem_filter.mp (triEdges_subset_edges (mem_filter.mp hA).2 hE)).2)).elim
    simp [ind,edges,he,hz]

#print axioms reserve_real_load_of_lattice
#print axioms reserve_initial_residual_real_span

end

end DLP.PaperC
