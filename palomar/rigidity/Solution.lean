module

public import CompleteCodegreeThreshold

@[expose] public section
noncomputable section

namespace DLP.PaperC.Palomar
open Finset SimpleGraph TypedTriangle
open scoped Classical symmDiff

theorem paperC_exact_sts_codegree_threshold :
    ∃ N : ℕ, ∀ n, N ≤ n → (n%6 = 1 ∨ n%6 = 3) →
      (∀ C : Complex (Fin n), C.graph = ⊤ → CompleteCodegreeAtLeast C (3*n/4-1) →
        ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (edges (TypedEncoding.host C)) Q) ∧
      (∃ C : Complex (Fin n), C.graph = ⊤ ∧ CompleteCodegreeAtLeast C (3*n/4-2) ∧
        ¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (edges (TypedEncoding.host C)) Q) :=
  DLP.PaperC.paperC_exact_sts_codegree_threshold

theorem paperC_complete_sts_face_stability :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) (M : ℕ),
      N ≤ n → C.graph = ⊤ → (n%6 = 1 ∨ n%6 = 3) →
      200*M ≤ 51*n → (∀ u v, u ≠ v → (C.missing u v).card ≤ M) →
      (¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (edges (TypedEncoding.host C)) Q) →
      ∃ H : Complex (Fin n), H.graph = ⊤ ∧ CompleteCodegreeAtLeast H (3*n/4-2) ∧
        (¬ ∃ Q, IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
          (edges (TypedEncoding.host H)) Q) ∧
        (C.faces ∆ H.faces).card ≤ n.choose 2 * (4*M+2-n)/3 + (4*M-n)*(n-1).choose 2 :=
  DLP.PaperC.paperC_complete_sts_face_stability

end DLP.PaperC.Palomar
