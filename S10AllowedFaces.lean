module

public import S10ActualInput

@[expose] public section

/-!
# Forbidden faces bound the nonzero triangle character

Allowed faces need not be exactly the character-zero triangles. The only
input is that their character sum vanishes. Additional forbidden zero-sum
faces are permitted, so the original missing-face codegree is an upper
bound for the actual nonzero-character codegree.
-/

namespace DLP.S10AllowedFaces

open DLP.S10ActualInput

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def forbiddenNeighbors (allowed : V → V → V → Prop) (u v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w ∧ ¬ allowed u v w

@[simp] theorem mem_forbiddenNeighbors (allowed : V → V → V → Prop) (u v w : V) :
    w ∈ forbiddenNeighbors G allowed u v ↔
      G.Adj u w ∧ G.Adj v w ∧ ¬ allowed u v w := by
  classical
  simp [forbiddenNeighbors]

/-- Every nonzero-even triangle is forbidden when allowed triangles have
character sum zero; zero-character triangles may still be forbidden. -/
theorem potentialBadNeighbors_subset_forbidden
    (allowed : V → V → V → Prop) (ell : V → V → ZMod 4)
    (hzero : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → allowed u v w →
      ell u v + ell u w + ell v w = 0)
    (u v : V) (huv : G.Adj u v) :
    potentialBadNeighbors G ell u v ⊆ forbiddenNeighbors G allowed u v := by
  intro w hw
  obtain ⟨huw, hvw, hsum⟩ := (mem_potentialBadNeighbors G ell u v w).mp hw
  apply (mem_forbiddenNeighbors G allowed u v w).mpr
  refine ⟨huw, hvw, ?_⟩
  intro ha
  have hz := hzero u v w huv huw hvw ha
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  exact h02 (hz.symm.trans hsum)

theorem potentialBadNeighbors_card_le_of_forbidden_bound
    (allowed : V → V → V → Prop) (ell : V → V → ZMod 4)
    (hzero : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → allowed u v w →
      ell u v + ell u w + ell v w = 0)
    (M : ℕ)
    (hmiss : ∀ u v, G.Adj u v → (forbiddenNeighbors G allowed u v).card ≤ M) :
    ∀ u v, G.Adj u v → (potentialBadNeighbors G ell u v).card ≤ M := by
  intro u v huv
  exact le_trans
    (Finset.card_le_card (potentialBadNeighbors_subset_forbidden G allowed ell hzero u v huv))
    (hmiss u v huv)

end DLP.S10AllowedFaces
