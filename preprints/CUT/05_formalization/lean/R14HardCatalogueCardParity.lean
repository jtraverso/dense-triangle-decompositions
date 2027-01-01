module

public import R14CatalogueParity

@[expose] public section

namespace DLP.Round14
open Finset

noncomputable section
open Classical

/-- The character of an ordinary decomposition is the parity of the
number of hard entries requested from the catalogue in R14 §7. -/
theorem hard_catalogue_card_parity {V : Type} [Fintype V]
    (C : Complex V) (Q : Finset (Finset V)) (h : ℕ) :
    decompositionParity (hardMark C) Q = (h : ZMod 2) ↔
      (Q.filter (fun T => T ∈ hardLayer C 4)).card % 2 = h % 2 := by
  have hsum : decompositionParity (hardMark C) Q =
      ((Q.filter (fun T => T ∈ hardLayer C 4)).card : ZMod 2) := by
    unfold decompositionParity hardMark
    rw [← sum_filter]
    simp
  rw [hsum,ZMod.natCast_eq_natCast_iff']

end
end DLP.Round14

#print axioms DLP.Round14.hard_catalogue_card_parity
