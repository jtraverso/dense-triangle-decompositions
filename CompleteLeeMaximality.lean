module

public import CompleteCodegreeThreshold
public import FourClassCertificate

@[expose] public section

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

/-- On the complete skeleton, an inclusion-maximal obstruction near
the forcing codegree contains every face of its Lee support. -/
theorem paperC_complete_sts_maximal_obstruction :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) (M : ℕ),
      N ≤ n → C.graph = ⊤ → (n % 6 = 1 ∨ n % 6 = 3) →
      200 * M ≤ 51 * n →
      (∀ u v, u ≠ v → (C.missing u v).card ≤ M) →
      (¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (edges (TypedEncoding.host C)) Q) →
      (∀ H : Complex (Fin n), H.graph = ⊤ → C.faces ⊆ H.faces →
        (¬ ∃ Q, IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
          (edges (TypedEncoding.host H)) Q) → H.faces ⊆ C.faces) →
      ∃ c : Fin n → Fin 4,
        (∀ i, Fintype.card {v : Fin n // c v = i} ≤ M) ∧
        (∑ e ∈ C.graph.edgeFinset, leeEdgeWeight (color ∘ c) e) = 2 ∧
        ∀ T : Finset (Fin n), T ∈ C.faces ↔ T.card = 3 ∧ (∑ v ∈ T, color (c v)) ≠ 0 := by
  obtain ⟨N,h200,hRecognize⟩ := complete_lee_obstruction
  refine ⟨N,?_⟩
  intro n C M hn hG hmod hM hmissing hno hMax
  obtain ⟨c,hSizes,hSupport,hCharge⟩ :=
    hRecognize n C M hn hG hmod hM hmissing hno
  let R : Complex (Fin n) := {
    graph := C.graph
    faces := (C.graph.cliqueFinset 3).filter fun T =>
      (∑ v ∈ T, color (c v)) ≠ 0
    face_valid := fun _ h => mem_cliqueFinset_iff.mp (mem_filter.mp h).1 }
  have hR (T : Finset (Fin n)) :
      T ∈ R.faces ↔ T.card = 3 ∧ (∑ v ∈ T, color (c v)) ≠ 0 := by
    simp [R,hG,mem_cliqueFinset_iff,isNClique_iff]
  have hSub : C.faces ⊆ R.faces := by
    intro T hT
    exact (hR T).mpr ⟨(C.face_valid T hT).card_eq,hSupport T hT⟩
  have hLarge (i : Fin 4) : 5 < Fintype.card {v : Fin n // c v = i} := by
    let size (j : Fin 4) := Fintype.card {v : Fin n // c v = j}
    have hSum : ∑ j, size j = n := by
      simpa [size] using Fintype.sum_fiberwise c (fun _ : Fin n => (1 : ℕ))
    have hRest : (∑ j ∈ (univ : Finset (Fin 4)).erase i, size j) ≤ 3*M := by
      calc
        _ ≤ ∑ _j ∈ (univ : Finset (Fin 4)).erase i, M := sum_le_sum (fun j _ => hSizes j)
        _ = _ := by simp [card_erase_of_mem (mem_univ i)]
    have hParts := sum_erase_add (univ : Finset (Fin 4)) size (mem_univ i)
    have hn' : 200 ≤ n := h200.trans hn
    change 5 < size i
    omega
  have hRNo : ¬ ∃ Q, IsDecomposition (TypedEncoding.host R) (TypedEncoding.types R)
      (edges (TypedEncoding.host R)) Q := by
    apply no_decomposition_of_four_class_obstruction (D := 1)
    exact ⟨c,hLarge,fun T hT => ((hR T).mp hT).2,hCharge⟩
  have hFaces : C.faces = R.faces := le_antisymm hSub (hMax R hG hSub hRNo)
  exact ⟨c,hSizes,hCharge,fun T => hFaces.symm ▸ hR T⟩

#print axioms paperC_complete_sts_maximal_obstruction

end
end DLP.PaperC
