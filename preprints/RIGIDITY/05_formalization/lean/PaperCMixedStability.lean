import LeeExactStability
import S18QuantitativeRigidity

namespace DLP.PaperC

open Finset SimpleGraph DLP.S10AllowedFaces DLP.S10PotentialNormalForm DLP.S11Density
open DLP.S18QuantitativeRigidity DLP.Structural SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

/-- Mixed stability from the original potential hypotheses in S18.
The constants are uniform in the host and its order. -/
theorem paperC_mixed_stability (η : ℝ) (hη : 0 < η) :
    ∃ (K δ : ℝ), 0 < K ∧ 0 < δ ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (C : Complex V)
        (D M : ℕ) (ell : V → V → ZMod 4)
        (_hD : ∀ u, Fintype.card V-(C.nbrs u).card ≤ D)
        (_hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
        (_hregion : 3*M+6*D < Fintype.card V)
        (_hsymm : ∀ u v, C.graph.Adj u v → ell u v = ell v u)
        (_heven : TriangleEven C.graph ell)
        (_hzero : ∀ u v w, C.Tri u v w → ell u v+ell u w+ell v w=0)
        (_hwitness : ∃ u v w, C.graph.Adj u v ∧ C.graph.Adj u w ∧ C.graph.Adj v w ∧
          ell u v+ell u w+ell v w=2),
        let n := Fintype.card V
        let s := 2*(D : ℝ)+4*(M : ℝ)-n
        η*n ≤ D → s ≤ δ*n →
        0 ≤ s ∧
        ∃ (U : Finset V) (q r : ℕ) (L : LeeBlockLabels (↥U) q),
          let ε := Real.sqrt (s/n)
          0 < q ∧ 0 < r ∧ U.card = 4*q*r ∧ n-U.card < 4*q ∧
          L.Balanced r ∧ |(n : ℝ)/D-(q : ℝ)| ≤ K*ε ∧
          ((skeletonDifferences (complexOnVertices C U).graph L.graph).card : ℝ) ≤ K*ε*n^2 ∧
          ((faceDifferences (complexOnVertices C U) L.complex).card : ℝ) ≤ K*ε*n^3 := by
  obtain ⟨K,δ,hK,hδ,hstability⟩ := lee_mixed_stability η hη
  refine ⟨K,δ,hK,hδ,?_⟩
  intro V _ _ C D M ell hD hM hregion hsymm heven hzero hwitness n s hηD hδs
  have hde : (fun a b : V => LinearOrder.toDecidableEq a b) =
      (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  let _ : DecidableEq V := fun a b => Classical.propDecidable (a=b)
  have hD' (u : V) : (closedMissing C.graph u).card ≤ D := by
    rw [closedMissing_card_eq]
    exact hD u
  have hM' (u v : V) (huv : C.graph.Adj u v) :
      (forbiddenNeighbors C.graph C.Tri u v).card ≤ M := by
    rw [forbiddenNeighbors_eq_missing]
    exact hde ▸ hM u v huv
  have hz (u v w : V) (ht : C.Tri u v w) : ell u v+ell u w+ell v w=0 := by
    change @Complex.Tri V (fun a b => Classical.propDecidable (a=b)) C u v w at ht
    rw [← hde] at ht
    exact hzero u v w ht
  obtain ⟨P⟩ := complex_quantitative_lee_rigidity C.graph C.Tri D M hD' hregion
    ell hsymm heven (fun u v w _ _ _ ht => hz u v w ht) hM' hwitness
  have hface : ∀ T ∈ C.faces, (∑ v ∈ T, color (P.colour v)) ≠ 0 := by
    intro T hT
    obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := card_eq_three.mp (C.face_valid T hT).card_eq
    obtain ⟨huv',huw',hvw'⟩ := C.tri_adj hT
    have hsame := P.triangles u v w huv' huw' hvw'
    have hw := leeWeight_completion (P.colour u) (P.colour v) (P.colour w)
    push_cast at hw
    rw [hz u v w hT,hw] at hsame
    intro hbad
    have he : P.colour w = leeCompletion (P.colour u) (P.colour v) :=
      (color_sum_zero_iff_lee_completion _ _ _).mp (by simpa [sum_insert,huv,huw,hvw,add_assoc] using hbad)
    rw [ite_eq_left he] at hsame
    exact (by decide : ¬((0 : ZMod 4) = 2)) hsame
  exact hstability V C P.colour hface D M (P.class_strict_margin hregion) hD hM hηD hδs

#print axioms paperC_mixed_stability

end
end DLP.PaperC
