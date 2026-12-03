module

public import SlackTransferResidual
public import SlackTransferLeeParameters
public import LeeLift
public import DLP.OptimizedAnalytic

@[expose] public section

open DLP Finset SimpleGraph
open scoped Classical BigOperators

noncomputable section

namespace DLP.PaperC.SlackTransfer.LeeFamily

def color (i : Fin 4) : LeeColor := ![0, (1, 0), (0, 1), (1, 1)] i

theorem color_injective : Function.Injective color := by decide

def label {j : ℕ} (x : Vertex j) : LeeColor := color (index x)

def rootEdge (j : ℕ) : Sym2 (Vertex j) := s(firstRoot j, secondRoot j)

def referenceGraph (j : ℕ) : SimpleGraph (Vertex j) :=
  (⊤ : SimpleGraph (Vertex j)).deleteEdges ({rootEdge j} : Set (Sym2 (Vertex j)))

/-- Delete the root edge and retain the nonzero Lee color sums. -/
def reference (j : ℕ) : Complex (Vertex j) where
  graph := referenceGraph j
  faces := ((referenceGraph j).cliqueFinset 3).filter fun T => (∑ x ∈ T, label x) ≠ 0
  face_valid _ h := mem_cliqueFinset_iff.mp (mem_filter.mp h).1

/-- Restore the root, with exactly the two chosen sets of completions. -/
def target (j : ℕ) : Complex (Vertex j) where
  graph := ⊤
  faces := (reference j).faces ∪ (candidates j).image fun w => {firstRoot j, secondRoot j, w}
  face_valid T h := by
    rcases mem_union.mp h with h | h
    · exact ((reference j).face_valid T h).mono le_top
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      obtain ⟨hua, hub⟩ := mem_candidates_ne_roots hw
      exact is3Clique_triple_iff.mpr ⟨roots_ne j, hua.symm, hub.symm⟩

theorem mem_reference (j : ℕ) (T : Finset (Vertex j)) :
    T ∈ (reference j).faces ↔
      (referenceGraph j).IsNClique 3 T ∧ (∑ x ∈ T, label x) ≠ 0 := by
  simp only [reference, mem_filter, mem_cliqueFinset_iff]

theorem reference_faces_subset_target (j : ℕ) : (reference j).faces ⊆ (target j).faces :=
  subset_union_left

theorem reference_root_not_adj (j : ℕ) : ¬ (referenceGraph j).Adj (firstRoot j) (secondRoot j) := by
  intro h
  exact (deleteEdges_adj.mp h).2 (by simp [rootEdge])

theorem mem_target_root_triangle (j : ℕ) (w : Vertex j)
    (hwa : w ≠ firstRoot j) (hwb : w ≠ secondRoot j) :
    ({firstRoot j, secondRoot j, w} : Finset (Vertex j)) ∈ (target j).faces ↔ w ∈ candidates j := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · exact (reference_root_not_adj j ((reference j).tri_adj h).1).elim
    · obtain ⟨z, hz, he⟩ := mem_image.mp h
      have hw : w ∈ ({firstRoot j, secondRoot j, z} : Finset (Vertex j)) := by rw [he]; simp
      have heq : w = z := by simpa [hwa, hwb] using hw
      exact heq.symm ▸ hz
  · intro hw
    exact mem_union_right _ (mem_image.mpr ⟨w, hw, rfl⟩)

theorem target_root_link (j : ℕ) :
    (target j).link (firstRoot j) (secondRoot j) = candidates j := by
  ext w
  constructor
  · intro h
    have ht := (target j).mem_link.mp h
    obtain ⟨_, ha, hb⟩ := (target j).tri_adj ht
    exact (mem_target_root_triangle j w ha.ne.symm hb.ne.symm).mp ht
  · intro hw
    obtain ⟨ha, hb⟩ := mem_candidates_ne_roots hw
    exact (target j).mem_link.mpr ((mem_target_root_triangle j w ha hb).mpr hw)

theorem target_root_missing_card (j : ℕ) :
    ((target j).missing (firstRoot j) (secondRoot j)).card = size j - 2 - 2 * apexCount j := by
  have hcommon : (target j).common (firstRoot j) (secondRoot j) =
      univ \ {firstRoot j, secondRoot j} := by
    ext w
    simp only [Complex.mem_common, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    change (firstRoot j ≠ w ∧ secondRoot j ≠ w) ↔ ¬ (w = firstRoot j ∨ w = secondRoot j)
    tauto
  rw [Complex.missing, hcommon, target_root_link]
  exact missingThirdVertices_card j

/-- The restored root alone exceeds the optimized missing-codegree
allowance for every member of the family. -/
theorem target_outside_optimized_region (j : ℕ) {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁)
    (hreg : d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1) :
    ¬ (target j).Dense d₁ d₂ := by
  intro hd
  have hmiss := hd.missing (firstRoot j) (secondRoot j) (roots_ne j)
  rw [target_root_missing_card] at hmiss
  have hn : 13 ≤ size j := by unfold size; omega
  have hk : 100 * apexCount j ≤ size j := by
    unfold apexCount
    omega
  have ht : 2 + 2 * apexCount j ≤ size j := by omega
  have hnr : (13 : ℝ) ≤ size j := by exact_mod_cast hn
  have hkr : 100 * (apexCount j : ℝ) ≤ size j := by exact_mod_cast hk
  have hord : (target j).order = size j := by simp [Complex.order]
  have hβ : d₂ ≤ OptimizedAnalytic.beta := by
    norm_num [OptimizedAnalytic.alpha, OptimizedAnalytic.beta] at hreg ⊢
    linarith
  have hmul := mul_le_mul_of_nonneg_right hβ (by positivity : (0 : ℝ) ≤ size j)
  have h₁ : 2 ≤ size j := by omega
  have h₂ : 2 * apexCount j ≤ size j - 2 := by omega
  rw [hord, Nat.cast_sub h₂, Nat.cast_sub h₁] at hmiss
  norm_num [OptimizedAnalytic.beta] at hmul
  push_cast at hmiss
  linarith

#print axioms target_root_missing_card
#print axioms target_outside_optimized_region

end DLP.PaperC.SlackTransfer.LeeFamily
