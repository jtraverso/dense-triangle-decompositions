module

public import S10MixedCore

@[expose] public section

/-!
# Choosing the smaller parity class without changing the potential

When the parity-one class is larger, parity is complemented together with
the edge signs prescribed by the modulo-four normal form. Missing pairs are
assigned `false` in this branch; no identity is required on absent edges.
-/

namespace DLP.S10ParityChoice

open DLP.S10MixedCore DLP.S10Parity DLP.S10PotentialNormalForm

variable {V : Type*}

def complementParity (p : V → Bool) (u : V) : Bool := !(p u)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def complementSigns (f : V → V → Bool) (p : V → Bool) (u v : V) : Bool :=
  if G.Adj u v then complementEdgeBit (p u) (p v) (f u v) else false

theorem complementSigns_diagonal (f : V → V → Bool) (p : V → Bool) (u : V) :
    complementSigns G f p u u = false := by
  simp [complementSigns]

theorem complementSigns_symmetric (f : V → V → Bool) (p : V → Bool)
    (hsym : ∀ u v, f u v = f v u) (u v : V) :
    complementSigns G f p u v = complementSigns G f p v u := by
  have hcomm : ∀ a b c : Bool, complementEdgeBit a b c = complementEdgeBit b a c := by decide
  by_cases huv : G.Adj u v
  · simp only [complementSigns, huv, huv.symm, ite_true]
    rw [hsym u v, hcomm]
  · have hvu : ¬G.Adj v u := fun hh => huv hh.symm
    simp [complementSigns, huv, hvu]

theorem complementSigns_edgePotential (f : V → V → Bool) (p : V → Bool)
    (u v : V) (huv : G.Adj u v) :
    edgePotential (complementParity p u) (complementParity p v)
      (complementSigns G f p u v) = edgePotential (p u) (p v) (f u v) := by
  simp only [complementParity, complementSigns, huv, ite_true]
  exact complement_preserves_edgePotential _ _ _

theorem complementSigns_badBit (f : V → V → Bool) (p : V → Bool)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    badBit (complementSigns G f p) (complementParity p) u v w = badBit f p u v w := by
  simp only [badBit, complementSigns, complementParity, huv, huw, hvw, ite_true]
  simp only [← parity_triangleBit_eq_fractional_triangleBit]
  exact complement_preserves_triangleBit _ _ _ _ _ _

variable [Fintype V]

theorem complementSigns_badNeighbors (f : V → V → Bool) (p : V → Bool)
    (u v : V) (huv : G.Adj u v) :
    badNeighbors G (complementSigns G f p) (complementParity p) u v =
      badNeighbors G f p u v := by
  ext w
  by_cases huw : G.Adj u w
  · by_cases hvw : G.Adj v w
    · simp only [mem_badNeighbors, huw, hvw, true_and,
        complementSigns_badBit G f p u v w huv huw hvw]
    · simp [hvw]
  · simp [huw]

/-- The complemented data retain the original numerical budgets. -/
def complementMixedData (f : V → V → Bool) (p : V → Bool) (h : MixedData G f p) :
    MixedData G (complementSigns G f p) (complementParity p) where
  D := h.D
  M := h.M
  symmetric := complementSigns_symmetric G f p h.symmetric
  diagonal := complementSigns_diagonal G f p
  missing := h.missing
  bad := by
    intro u v huv
    rw [complementSigns_badNeighbors G f p u v huv]
    exact h.bad u v huv

omit [DecidableRel G.Adj] in
theorem complementParity_true_card (p : V → Bool) :
    (Finset.univ.filter fun x => complementParity p x = true).card =
      (Finset.univ.filter fun x => p x = false).card := by
  simp [complementParity]

omit [DecidableRel G.Adj] in
theorem complementParity_false_card (p : V → Bool) :
    (Finset.univ.filter fun x => complementParity p x = false).card =
      (Finset.univ.filter fun x => p x = true).card := by
  simp [complementParity]

/-- Choose the parity-one class to be no larger than the parity-zero class,
while preserving every actual edge potential and every actual triangle bit. -/
theorem exists_minority_parity (f : V → V → Bool) (p : V → Bool)
    (h : MixedData G f p) :
    ∃ (p' : V → Bool) (f' : V → V → Bool) (h' : MixedData G f' p'),
      h'.D = h.D ∧ h'.M = h.M ∧
      (Finset.univ.filter fun x => p' x = true).card ≤
        (Finset.univ.filter fun x => p' x = false).card ∧
      (∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        badBit f' p' u v w = badBit f p u v w) ∧
      (∀ u v, G.Adj u v →
        edgePotential (p' u) (p' v) (f' u v) = edgePotential (p u) (p v) (f u v)) := by
  by_cases hs : (Finset.univ.filter fun x => p x = true).card ≤
      (Finset.univ.filter fun x => p x = false).card
  · exact ⟨p, f, h, rfl, rfl, hs, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  · refine ⟨complementParity p, complementSigns G f p, complementMixedData G f p h,
      rfl, rfl, ?_, complementSigns_badBit G f p, complementSigns_edgePotential G f p⟩
    rw [complementParity_true_card, complementParity_false_card]
    omega

end DLP.S10ParityChoice
