import ThreeBlockTemplateAssembly

namespace DLP.PaperC

open Finset

noncomputable section

variable {I : Type*} (X : I → Type*) [Fintype I] [∀ i, Fintype (X i)]

/-- Summing the full-template incidence over a pair of cells gives the
quotient incidence. -/
theorem template_quotient_marginal
    (G : ∀ x y z, X x → X y → X z → ℝ) (F : ∀ x y, X x → X y → ℝ)
    (hF : ∀ x y u v, (∑ z, ∑ w, G x y z u v w) = F x y u v) (x y : I) :
    (∑ z, ∑ u, ∑ v, ∑ w, G x y z u v w) = templateBlockMass X F x y := by
  unfold templateBlockMass
  simp only [← hF x y]
  calc
    (∑ z, ∑ u, ∑ v, ∑ w, G x y z u v w) =
      ∑ u, ∑ z, ∑ v, ∑ w, G x y z u v w := sum_comm
    _ = ∑ u, ∑ v, ∑ z, ∑ w, G x y z u v w := by
      exact sum_congr rfl (fun _ _ => sum_comm)

/-- Fixing the root vertex and summing over the opposite pair gives the
unadjusted link incidence. -/
theorem template_link_marginal
    (G : ∀ x y z, X x → X y → X z → ℝ) (F : ∀ x y, X x → X y → ℝ)
    (hF : ∀ x y u v, (∑ z, ∑ w, G x y z u v w) = F x y u v) (x y : I) (u : X x) :
    (∑ z, ∑ v, ∑ w, G x y z u v w) = ∑ v, F x y u v := by
  simp only [← hF x y]
  exact sum_comm

private noncomputable def templateChoose (P : I → Prop) : Option I := by
  classical
  exact if h : ∃ z, P z then some h.choose else none

private theorem templateChoose_mem {P : I → Prop} {z : I}
    (h : templateChoose P = some z) : P z := by
  classical
  unfold templateChoose at h
  split_ifs at h with he
  obtain rfl := Option.some.inj h
  exact he.choose_spec

private theorem templateChoose_none {P : I → Prop} (h : templateChoose P = none) :
    ∀ z, ¬ P z := by
  classical
  unfold templateChoose at h
  split_ifs at h with he
  exact fun z hz => he ⟨z, hz⟩

/-- A single choice of completing cell works for each unoriented pair.
When there is no completing cell, its demand is zero by full incidence. -/
theorem template_exists_route (P : I → I → I → Prop)
    (G : ∀ x y z, X x → X y → X z → ℝ) (F : ∀ x y, X x → X y → ℝ)
    (hP : ∀ x y z, P y x z ↔ P x y z)
    (hG : ∀ x y z, ¬ P x y z → ∀ u v w, G x y z u v w = 0)
    (hF : ∀ x y u v, (∑ z, ∑ w, G x y z u v w) = F x y u v) :
    ∃ route : I → I → Option I,
      (∀ x y, route y x = route x y) ∧
      (∀ x y z, route x y = some z → P x y z) ∧
      (∀ x y, route x y = none → ∀ u v, F x y u v = 0) := by
  let route := fun x y => templateChoose (P x y)
  refine ⟨route, ?_, ?_, ?_⟩
  · intro x y
    have he : P y x = P x y := funext (fun z => propext (hP x y z))
    exact congrArg templateChoose he
  · intro x y z h
    exact templateChoose_mem h
  · intro x y h u v
    rw [← hF x y]
    have hz (z : I) : ∑ w, G x y z u v w = 0 := by
      simp only [hG x y z (templateChoose_none h z) u v, sum_const_zero]
    simp only [hz, sum_const_zero]

#print axioms template_quotient_marginal
#print axioms template_link_marginal
#print axioms template_exists_route

end

end DLP.PaperC
