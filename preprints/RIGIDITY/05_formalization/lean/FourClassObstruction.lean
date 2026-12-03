import FourClassCertificate
import PaperACharacter
import RecognitionBudgets
import S18QuantitativeRigidity

namespace DLP.PaperC

open DLP Finset SimpleGraph TypedTriangle Round14 Round15
open DLP.S10AllowedFaces DLP.S10PotentialNormalForm DLP.S11Density
open DLP.S18QuantitativeRigidity
open Classical

noncomputable section

open SlackTransfer.LeeFamily

variable {V : Type} [Fintype V]

private theorem color_weight_eq (i j : Fin 4) :
    (DLP.Structural.leeWeight i j : ZMod 4) = leeWeight (color i) (color j) := by
  revert i j
  decide

private theorem four_class_obstruction_of_character (C : Complex V) (D M : ℕ)
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (hregion : 3 * M + 6 * D < Fintype.card V)
    (p : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4)
    (hzero : ∀ T ∈ C.faces, p (ind (triEdges T)) = 0)
    (heven : ∀ T, C.graph.IsNClique 3 T → p (ind (triEdges T)) = 0 ∨ p (ind (triEdges T)) = 2)
    (hspan : ind C.graph.edgeFinset ∈ Trades.faceLattice (C.graph.cliqueFinset 3))
    (htarget : p (ind C.graph.edgeFinset) = 2) :
    FourClassObstruction C D := by
  let ell (a b : V) := p (Trades.edgeVector a b)
  have hsym (a b : V) (_ : C.graph.Adj a b) : ell a b = ell b a := by
    dsimp [ell, Trades.edgeVector]
    rw [show s(a, b) = s(b, a) from Sym2.eq_swap]
  have triangle (a b d : V) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
      p (ind (triEdges {a,b,d})) = ell a b + ell a d + ell b d := by
    change p (Trades.triangleVector a b d) = _
    rw [Trades.triangleVector_eq hab had hbd, map_add, map_add]
  have hD' (u : V) : (closedMissing C.graph u).card ≤ D := by
    rw [closedMissing_card_eq]
    exact hD u
  have hM' (u v : V) (huv : C.graph.Adj u v) :
      (forbiddenNeighbors C.graph C.Tri u v).card ≤ M := by
    rw [forbiddenNeighbors_eq_missing]
    exact hM u v huv
  have hEven : TriangleEven C.graph ell := by
    intro a b d hab had hbd
    rw [← triangle a b d hab.ne had.ne hbd.ne]
    rcases heven _ (is3Clique_triple_iff.mpr ⟨hab, had, hbd⟩) with h | h <;> rw [h] <;> decide
  have hZero (a b d : V) (hab : C.graph.Adj a b) (had : C.graph.Adj a d)
      (hbd : C.graph.Adj b d) (h : C.Tri a b d) : ell a b + ell a d + ell b d = 0 := by
    rw [← triangle a b d hab.ne had.ne hbd.ne]
    exact hzero _ h
  have hWitness := character_two_on_some_triangle C p heven hspan
    (fun hz => (by decide : (2 : ZMod 4) ≠ 0) (htarget.symm.trans hz))
  obtain ⟨Q⟩ := complex_quantitative_lee_rigidity C.graph C.Tri D M hD' hregion
    ell hsym hEven hZero hM' hWitness
  let c := color ∘ Q.colour
  let q := leeCharacter c
  have hAgree (a b d : V) (hab : C.graph.Adj a b) (had : C.graph.Adj a d)
      (hbd : C.graph.Adj b d) : p (Trades.triangleVector a b d) =
        q (Trades.triangleVector a b d) := by
    change p (ind (triEdges {a,b,d})) = _
    rw [triangle a b d hab.ne had.ne hbd.ne, Q.triangles a b d hab had hbd]
    rw [Trades.triangleVector_eq hab.ne had.ne hbd.ne, map_add, map_add]
    simp only [q, leeCharacter_edge, color_weight_eq, c, Function.comp_apply]
  apply four_class_obstruction_of_recognized_character C D Q.colour p
    (Q.class_strict_margin hregion) hzero hspan htarget
  intro T hT
  obtain ⟨a, b, d, _, _, _, rfl⟩ := card_eq_three.mp hT.card_eq
  obtain ⟨ab, ad, bd⟩ := is3Clique_triple_iff.mp hT
  exact hAgree a b d ab ad bd

/-- In the common density region, failure of exact decomposition is
equivalent to a four-class obstruction on the original complex. -/
theorem paperC_four_class_obstruction (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ} (D M : ℕ),
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ →
      (∀ u, n - (C.nbrs u).card ≤ D) →
      (∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M) →
      3 * M + 6 * D < n →
      (∀ v, Even (C.graph.degree v)) → 3 ∣ C.graph.edgeFinset.card →
      ((¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (edges (TypedEncoding.host C)) Q) ↔ FourClassObstruction C D) := by
  obtain ⟨N, hN⟩ := paperA_character_of_no_decomposition σ hσ
  refine ⟨N, ?_⟩
  intro n C d₁ d₂ D M hn hd hd₁ hd₂ hbudget hD hM hregion hdegree hedges
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hD' (u : Fin n) : Fintype.card (Fin n) - (C.nbrs u).card ≤ D := by
    simpa only [Fintype.card_fin] using hD u
  have hM' (u v : Fin n) (huv : C.graph.Adj u v) :
      (@Complex.missing _ _ (fun a b => Classical.propDecidable (a = b)) C u v).card ≤ M :=
    hinst ▸ hM u v huv
  refine ⟨?_, ?_⟩
  · intro hnone
    have harith := ordinaryArithmetic_edgeFinset C.graph hdegree hedges
    obtain ⟨hspan, q, hqzero, hqeven, hqtarget⟩ := hN n C hn hd hd₁ hd₂ hbudget harith hnone
    try rw [hinst] at hspan
    exact four_class_obstruction_of_character C D M hD' hM'
      (by simpa only [Fintype.card_fin] using hregion) q hqzero hqeven hspan hqtarget
  · exact no_decomposition_of_four_class_obstruction C

#print axioms paperC_four_class_obstruction

end
end DLP.PaperC
