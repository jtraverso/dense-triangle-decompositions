module

public import DLP.Complex
public import S10AllowedFaces
public import S11Density

@[expose] public section

namespace DLP.PaperC

open Finset DLP.S10AllowedFaces DLP.S11Density
open scoped Classical

variable {V : Type} [Fintype V]

theorem closedMissing_card_eq (C : Complex V) (u : V) :
    (closedMissing C.graph u).card = Fintype.card V - (C.nbrs u).card := by
  have h : closedMissing C.graph u = univ \ C.nbrs u := by
    ext v
    simp
  rw [h, card_sdiff_of_subset (subset_univ _), card_univ]

theorem forbiddenNeighbors_eq_missing (C : Complex V) (u v : V) :
    forbiddenNeighbors C.graph C.Tri u v = C.missing u v := by
  ext w
  simp [Complex.missing, and_assoc]

#print axioms closedMissing_card_eq
#print axioms forbiddenNeighbors_eq_missing

end DLP.PaperC
