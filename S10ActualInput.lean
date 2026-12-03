module

public import S10ParityChoice

@[expose] public section

/-!
# Actual modulo-four graph potentials supply the mixed-host data

The bad-completion cap is imposed directly on actual graph triangles whose
potential sum is two. The parity, binary sign matrix, smaller parity class
and all normal-form identities are constructed from those graph hypotheses.
-/

namespace DLP.S10ActualInput

open DLP.S11Density DLP.S10PotentialNormalForm DLP.S10Parity
open DLP.S10MixedCore DLP.S10ParityChoice

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Actual completions of an edge whose potential sum is two modulo four. -/
def potentialBadNeighbors (ell : V → V → ZMod 4) (u v : V) : Finset V :=
  Finset.univ.filter fun x =>
    G.Adj u x ∧ G.Adj v x ∧ ell u v + ell u x + ell v x = 2

@[simp] theorem mem_potentialBadNeighbors (ell : V → V → ZMod 4) (u v x : V) :
    x ∈ potentialBadNeighbors G ell u v ↔
      G.Adj u x ∧ G.Adj v x ∧ ell u v + ell u x + ell v x = 2 := by
  simp [potentialBadNeighbors]

omit [Fintype V] [DecidableRel G.Adj] in
/-- The complete bit identity, restricted to present graph triangles. -/
theorem badBit_true_iff_triangle_sum_two
    (ell : V → V → ZMod 4) (p : V → Bool) (f : V → V → Bool)
    (hForm : ∀ u v, G.Adj u v → ell u v = edgePotential (p u) (p v) (f u v))
    (u v x : V) (huv : G.Adj u v) (hux : G.Adj u x) (hvx : G.Adj v x) :
    badBit f p u v x = true ↔ ell u v + ell u x + ell v x = 2 := by
  have hsum : ell u v + ell u x + ell v x = 2 * bit4 (badBit f p u v x) := by
    simpa only [badBit, parity_triangleBit_eq_fractional_triangleBit] using
      triangle_sum_of_normal_form G ell p f hForm u v x huv hux hvx
  have hid : ∀ b : Bool, (2 : ZMod 4) * bit4 b = 2 ↔ b = true := by decide
  rw [hsum]
  exact (hid _).symm

theorem badNeighbors_eq_potentialBadNeighbors
    (ell : V → V → ZMod 4) (p : V → Bool) (f : V → V → Bool)
    (hForm : ∀ u v, G.Adj u v → ell u v = edgePotential (p u) (p v) (f u v))
    (u v : V) (huv : G.Adj u v) :
    badNeighbors G f p u v = potentialBadNeighbors G ell u v := by
  ext x
  by_cases hux : G.Adj u x
  · by_cases hvx : G.Adj v x
    · simp only [mem_badNeighbors, mem_potentialBadNeighbors, hux, hvx, true_and,
        badBit_true_iff_triangle_sum_two G ell p f hForm u v x huv hux hvx]
    · simp [hvx]
  · simp [hux]

/-- The original finite graph potential constructs `MixedData`; the binary
matrix and vertex parity are conclusions rather than input hypotheses. -/
theorem exists_mixed_data_of_actual_potential
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hbad : ∀ u v, G.Adj u v → (potentialBadNeighbors G ell u v).card ≤ M) :
    ∃ (p : V → Bool) (f : V → V → Bool) (h : MixedData G f p),
      h.D = D ∧ h.M = M ∧
      (∀ u v, G.Adj u v → ell u v = edgePotential (p u) (p v) (f u v)) := by
  obtain ⟨p, f, hsym, hdiag, _, hform⟩ :=
    exists_symmetric_normal_form_of_closedMissing_bound G D hD hdense ell hSymm hEven
  let h : MixedData G f p := {
    D := D
    M := M
    symmetric := hsym
    diagonal := hdiag
    missing := hD
    bad := by
      intro u v huv
      rw [badNeighbors_eq_potentialBadNeighbors G ell p f hform u v huv]
      exact hbad u v huv }
  exact ⟨p, f, h, rfl, rfl, hform⟩

/-- The graph potential also constructs a parity choice with the parity-one
class no larger than its complement, preserving the actual edge potentials. -/
theorem exists_minority_mixed_data_of_actual_potential
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hbad : ∀ u v, G.Adj u v → (potentialBadNeighbors G ell u v).card ≤ M) :
    ∃ (p : V → Bool) (f : V → V → Bool) (h : MixedData G f p),
      h.D = D ∧ h.M = M ∧
      (Finset.univ.filter fun x => p x = true).card ≤
        (Finset.univ.filter fun x => p x = false).card ∧
      (∀ u v, G.Adj u v → ell u v = edgePotential (p u) (p v) (f u v)) ∧
      (∀ u v x, G.Adj u v → G.Adj u x → G.Adj v x →
        (badBit f p u v x = true ↔ ell u v + ell u x + ell v x = 2)) := by
  obtain ⟨p, f, h, hD', hM', hform⟩ :=
    exists_mixed_data_of_actual_potential G D M hD hdense ell hSymm hEven hbad
  obtain ⟨p', f', h', hD'', hM'', hsmall, _, hpotential⟩ := exists_minority_parity G f p h
  have hform' (u v : V) (huv : G.Adj u v) :
      ell u v = edgePotential (p' u) (p' v) (f' u v) :=
    (hform u v huv).trans (hpotential u v huv).symm
  exact ⟨p', f', h', hD''.trans hD', hM''.trans hM', hsmall, hform',
    badBit_true_iff_triangle_sum_two G ell p' f' hform'⟩

end DLP.S10ActualInput
