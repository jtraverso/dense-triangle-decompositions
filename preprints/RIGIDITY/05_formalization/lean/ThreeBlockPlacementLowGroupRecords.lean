import ThreeBlockPlacementGroupSplit
import ThreeBlockPlacementLowGroupPhase

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

/-- The actual records of a group determine which types to place
first. After those placements, the physical residual has the
records of the bulk internal types, high crossings, and later
types. The bounds retain the directions needed for the next part. -/
theorem placement_low_group_from_records (G : Host V I) (FTypes : Set (Multiset I))
    (active current : Finset C) (size : C → ℝ) (types : List (PlacementDemand cell))
    (used : Finset (Sym2 V)) (E F q : ℕ)
    {W m M b₀ A δ ε R τ θ : ℝ}
    (hUsed : ∀ u v, cell u ∈ active → v ∈ active → placementDirectedDegree cell used u v ≤ E+F)
    (hOrder : types.Pairwise (fun P T => P.count ≤ T.count)) (hLen : types.length ≤ q)
    (hAllowed : ∀ P ∈ types, P.Allows G FTypes)
    (hActive : ∀ P ∈ types, ∀ x, P.Contains x → x ∈ active)
    (hSize : ∀ x ∈ active, m ≤ size x) (hm : 0 < m) (hW : 0 ≤ W) (hA : 0 < A)
    (hb₀ : 0 < b₀) (hR : 0 ≤ R) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hCurrent : ∀ x ∈ current, size x ≤ M)
    (hLater : ∀ x, x ∈ active → x ∉ current → M ≤ ε*size x)
    (hGap : (E : ℝ) ≤ ε*m)
    (hLarge : ∀ P ∈ types, A*(E+1) ≤ (P.count : ℝ) ∧ b₀ ≤ (P.count : ℝ))
    (hWidth : ∀ P ∈ types, ∀ u, P.Contains (cell u) → (P.degree u : ℝ) ≤ (P.count : ℝ)/size (cell u)+W)
    (hCut : ∀ P ∈ types, (∀ x, P.Contains x → x ∈ current) →
      (P.count : ℝ) ≤ τ*m^2 ∨ θ*m^2 ≤ (P.count : ℝ))
    (hDensity : max τ (R/m) ≤ δ)
    (hSmall : 1/m+W/b₀ +
      2*(2*(ε+F/m) + 2*(W/A+W*F/b₀) + (4*(q : ℝ)+2)*(δ+2*(W/m)+W^2/b₀)) < 1)
    (hLedger : ∀ u x, placementDirectedDegree cell (edges G \ used) u x =
      placementLoadSum types u x) :
    ∃ (D : Finset (Finset V)) (remaining : List (PlacementDemand cell)),
      remaining.Sublist types ∧
      (∀ P ∈ remaining, P.afterLowGroup current size m R θ) ∧
      IsDecomposition G FTypes (D.biUnion triEdges) D ∧
      Disjoint (D.biUnion triEdges) used ∧
      (∀ e ∈ D.biUnion triEdges, ∀ u ∈ e, cell u ∈ active) ∧
      (∀ u x, placementDirectedDegree cell (edges G \ (used ∪ D.biUnion triEdges)) u x =
        placementLoadSum remaining u x) ∧
      (∀ u x, cell u ∈ active → x ∈ active →
        (placementDirectedDegree cell (used ∪ D.biUnion triEdges) u x : ℝ) ≤ E+F+q*(R+τ*m+W)) ∧
      (∀ u x, cell u ∈ active → x ∈ active → (cell u ∉ current ∨ x ∉ current) →
        (placementDirectedDegree cell (used ∪ D.biUnion triEdges) u x : ℝ) ≤ E+F+q*(R+W)) ∧
      (∀ u x, cell u ∈ active → x ∈ active → cell u ∉ current → x ∉ current →
        (placementDirectedDegree cell (used ∪ D.biUnion triEdges) u x : ℝ) ≤ E+F+q*(ε*R+W)) ∧
      placementLaterRecords current remaining = placementLaterRecords current types := by
  obtain ⟨low,remaining,hLow,hRest,hCases,hClass,hSplit,hLaterRecords⟩ :=
    placement_group_split_from_records current types size hR hCut
  obtain ⟨D,hD,hApart,hInside,hRecords,hCap,hCross,hOpposite⟩ :=
    placement_low_group_phase G FTypes active current size low used (placementLoadSum remaining) E F q
      hUsed (hOrder.sublist hLow) (hLow.length_le.trans hLen) (fun P hp => hAllowed P (hLow.subset hp))
      (fun P hp => hActive P (hLow.subset hp)) hSize hm hW hA hb₀ hR hτ hε
      hCurrent hLater hGap (fun P hp => hLarge P (hLow.subset hp))
      (fun P hp => hWidth P (hLow.subset hp)) hCases hDensity hSmall
      (fun u x => (hLedger u x).trans (hSplit u x).symm)
  exact ⟨D,remaining,hRest,hClass,hD,hApart,hInside,hRecords,hCap,hCross,hOpposite,hLaterRecords⟩

#print axioms placement_low_group_from_records

end

end DLP.PaperC
