module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section

open Finset

namespace DLP.PaperC.SlackTransfer.LeeFamily

/-- The index starts at order thirteen so the two roots are always present. -/
def size (j : ℕ) : ℕ := 12 * j + 13

abbrev Vertex (j : ℕ) := Fin (size j)

def firstRoot (j : ℕ) : Vertex j := ⟨1, by unfold size; omega⟩

def secondRoot (j : ℕ) : Vertex j := ⟨5, by unfold size; omega⟩

theorem roots_ne (j : ℕ) : firstRoot j ≠ secondRoot j := by
  intro h
  have he := congrArg Fin.val h
  change 1 = 5 at he
  omega

def index {j : ℕ} (x : Vertex j) : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by decide)⟩

def apexCount (j : ℕ) : ℕ := size j / 100

def apex (j : ℕ) (c : Fin 4) (i : Fin (apexCount j)) : Vertex j :=
  ⟨8 + 4 * i.val + c.val, by
    have hi := i.isLt
    have hc := c.isLt
    unfold apexCount size at hi ⊢
    omega⟩

def apices (j : ℕ) (c : Fin 4) : Finset (Vertex j) := univ.image (apex j c)

theorem index_apex (j : ℕ) (c : Fin 4) (i : Fin (apexCount j)) : index (apex j c i) = c := by
  apply Fin.ext
  change (8 + 4 * i.val + c.val) % 4 = c.val
  have hc := c.isLt
  omega

theorem apices_card (j : ℕ) (c : Fin 4) : (apices j c).card = apexCount j := by
  unfold apices
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro i k h
  apply Fin.ext
  have he := congrArg Fin.val h
  change 8 + 4 * i.val + c.val = 8 + 4 * k.val + c.val at he
  omega

theorem mem_apices_index {j : ℕ} {c : Fin 4} {w : Vertex j} (hw : w ∈ apices j c) :
    index w = c := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hw
  exact index_apex j c i

theorem mem_apices_ne_roots {j : ℕ} {c : Fin 4} {w : Vertex j} (hw : w ∈ apices j c) :
    w ≠ firstRoot j ∧ w ≠ secondRoot j := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hw
  constructor <;> intro h
  · have he := congrArg Fin.val h
    change 8 + 4 * i.val + c.val = 1 at he
    omega
  · have he := congrArg Fin.val h
    change 8 + 4 * i.val + c.val = 5 at he
    omega

def candidates (j : ℕ) : Finset (Vertex j) := apices j 0 ∪ apices j 1

theorem candidates_card (j : ℕ) : (candidates j).card = 2 * apexCount j := by
  have hdisj : Disjoint (apices j 0) (apices j 1) := by
    apply Finset.disjoint_left.mpr
    intro w h₀ h₁
    exact (by decide : (0 : Fin 4) ≠ 1)
      ((mem_apices_index h₀).symm.trans (mem_apices_index h₁))
  rw [candidates, card_union_of_disjoint hdisj, apices_card, apices_card]
  omega

theorem mem_candidates_ne_roots {j : ℕ} {w : Vertex j} (hw : w ∈ candidates j) :
    w ≠ firstRoot j ∧ w ≠ secondRoot j :=
  (mem_union.mp hw).elim mem_apices_ne_roots mem_apices_ne_roots

def missingThirdVertices (j : ℕ) : Finset (Vertex j) :=
  (univ \ {firstRoot j, secondRoot j}) \ candidates j

theorem missingThirdVertices_card (j : ℕ) :
    (missingThirdVertices j).card = size j - 2 - 2 * apexCount j := by
  have hsub : candidates j ⊆ univ \ {firstRoot j, secondRoot j} := by
    intro w hw
    obtain ⟨ha, hb⟩ := mem_candidates_ne_roots hw
    simp [ha, hb]
  rw [missingThirdVertices, card_sdiff_of_subset hsub,
    card_sdiff_of_subset (subset_univ _), card_pair (roots_ne j),
    card_univ, Fintype.card_fin, candidates_card]

/-- The deleted completions at the distinguished edge exceed four
fifths of the host order, uniformly throughout the family. -/
theorem missingThirdVertices_gt_four_fifths (j : ℕ) :
    4 * size j < 5 * (missingThirdVertices j).card := by
  rw [missingThirdVertices_card]
  simp only [apexCount, size]
  omega

#print axioms candidates_card
#print axioms missingThirdVertices_card
#print axioms missingThirdVertices_gt_four_fifths

end DLP.PaperC.SlackTransfer.LeeFamily
