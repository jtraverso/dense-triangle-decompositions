import ThreeBlockTemplatePhysical
import RequestProject.TypedTriangle.Lattice

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type*} [Fintype V]

/-- Read an integral symmetric weight once per unordered face. -/
def templateIntegerPhysicalWeight (g : V → V → V → ℤ) (T : Finset V) : ℤ :=
  if h : ∃ p : V × V × V, ({p.1,p.2.1,p.2.2} : Finset V) = T then
    g h.choose.1 h.choose.2.1 h.choose.2.2
  else 0

private theorem template_integer_physical_cast (g : V → V → V → ℤ) (T : Finset V) :
    (templateIntegerPhysicalWeight g T : ℝ) =
      templatePhysicalFaceWeight (fun a b c => (g a b c : ℝ)) T := by
  unfold templateIntegerPhysicalWeight templatePhysicalFaceWeight
  split_ifs <;> simp

/-- An integer family on ordered vertex triples is a physical lattice
witness when it is symmetric, supported on allowed triples and gives
the edge loads. No factorial or other division enters the passage to
the unordered lattice. -/
theorem template_integer_ordered_lattice (H : Host V I) (F : Set (Multiset I))
    (g : V → V → V → ℤ) (d : Sym2 V → ℤ)
    (hSwap : ∀ a b c, g b a c = g a b c) (hRotate : ∀ a b c, g b c a = g a b c)
    (hSupport : ∀ a b c, ¬ IsAllowed H F {a,b,c} → g a b c = 0)
    (hLoad : ∀ a b, (∑ c : V, g a b c) = d s(a,b))
    (hDiag : ∀ a, d s(a,a) = 0) : d ∈ lattice H F := by
  let w := templateIntegerPhysicalWeight g
  let gr (a b c : V) : ℝ := g a b c
  have hs (a b c : V) : gr b a c = gr a b c := by simp only [gr,hSwap]
  have hr (a b c : V) : gr b c a = gr a b c := by simp only [gr,hRotate]
  have h' (a b : V) (hab : a ≠ b) :
      (∑ T ∈ (allowed H F).filter (fun T => s(a,b) ∈ triEdges T), w T) = d s(a,b) := by
    have he := template_physical_incidence H F (fun T => (w T : ℝ)) hab
    have hTerm (c : V) :
        (if IsAllowed H F {a,b,c} then (w {a,b,c} : ℝ) else 0) = gr a b c := by
      by_cases hc : IsAllowed H F {a,b,c}
      · rw [ite_eq_left hc, show (w {a,b,c} : ℝ) = templatePhysicalFaceWeight gr {a,b,c}
          from template_integer_physical_cast g {a,b,c},
          templatePhysicalFaceWeight_apply gr hs hr hc.1]
      · simp [hc,gr,hSupport a b c hc]
    simp only [hTerm,gr,← Int.cast_sum,hLoad] at he
    exact_mod_cast he
  have hCollect (e : Sym2 V) :
      (∑ T ∈ allowed H F, (w T • ind (triEdges T)) e) =
        ∑ T ∈ (allowed H F).filter (fun T => e ∈ triEdges T), w T := by
    rw [sum_filter]
    apply sum_congr rfl
    intro T _
    change w T * ind (triEdges T) e = _
    by_cases he : e ∈ triEdges T <;> simp [ind,he]
  have hEq : (∑ T ∈ allowed H F, w T • ind (triEdges T)) = d := by
    funext e
    rw [Finset.sum_apply,hCollect]
    induction e using Sym2.ind with
    | _ a b =>
      by_cases hab : a = b
      · subst b
        rw [hDiag]
        simp [mem_triEdges]
      · exact h' a b hab
  rw [← hEq]
  apply Submodule.sum_mem
  intro T ht
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨T,(mem_filter.mp ht).2,rfl⟩

#print axioms template_integer_ordered_lattice

end

end DLP.PaperC
