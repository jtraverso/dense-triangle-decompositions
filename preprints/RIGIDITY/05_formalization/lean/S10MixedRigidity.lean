module

public import S10ActualInput
public import S10ParityBounds
public import S10TwinExistence
public import S10MixedNormalization
public import S10MajorityStructure
public import S10LeeColouring
public import S11BoundaryTarget

@[expose] public section

/-!
# Mixed-host rigidity from the original modulo-four potential

This module composes the actual-input normal form, Frobenius twin existence,
minority bounds and switching normalization. The intermediate presentation
records the original triangle sums, so switching never silently replaces the
potential whose final target is being studied.
-/

namespace DLP.S10MixedRigidity

open DLP.S11Density DLP.S10Parity DLP.S10PotentialNormalForm
open DLP.S10ActualInput DLP.S10MixedCore DLP.S10ParityBounds
open DLP.S10TwinExistence DLP.S10MixedNormalization DLP.S10MaximalClique
open DLP.S10MajorityStructure DLP.S11BoundaryTarget
open DLP.S10LeeColouring
open DLP.S2GraphBridge DLP.Structural

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A normalized presentation of the original potential's triangle sums.
Every structural field is constructed in the theorem below. -/
structure NormalizedPotential (ell : V → V → ZMod 4) (D M : ℕ) where
  parity : V → Bool
  signs : V → V → Bool
  data : MixedData G signs parity
  D_eq : data.D = D
  M_eq : data.M = M
  minority : (parityClass parity true).card ≤ (parityClass parity false).card
  small : (parityClass parity true).card ≤ data.M + 2 * data.D
  large : 3 * data.D < (parityClass parity true).card
  normal : MinorityNormalized G signs parity
  triangles : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
    ell u v + ell u w + ell v w = 2 * bit4 (badBit signs parity u v w)

/-- Construct all normalization data from actual edge and triangle counts. -/
theorem exists_normalized_potential
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hregion : 3 * M + 6 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hbad : ∀ u v, G.Adj u v → (potentialBadNeighbors G ell u v).card ≤ M)
    (hwitness : ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
      ell u v + ell u w + ell v w = 2) :
    Nonempty (NormalizedPotential G ell D M) := by
  classical
  obtain ⟨p, f, h, hDeq, hMeq, hminority, hform, hbits⟩ :=
    exists_minority_mixed_data_of_actual_potential G D M hD (by omega)
      ell hSymm hEven hbad
  have hregion' : 3 * h.M + 6 * h.D < Fintype.card V := by
    rw [hDeq, hMeq]
    exact hregion
  have hnontrivial : HasBadTriangle G f p := by
    obtain ⟨u, v, w, huv, huw, hvw, hsum⟩ := hwitness
    exact ⟨u, v, w, huv, huw, hvw, (hbits u v w huv huw hvw).mpr hsum⟩
  have hboth := both_parities G f p h hregion' hnontrivial
  obtain ⟨u, v, huv, htwin⟩ := exists_adjacent_twin G f p h hregion'
  have hsmall := minority_card_upper_of_twin_edge G f p h hregion' hminority u v huv htwin
  have hlarge := minority_card_gt_three_D G f p h hregion' hminority hboth.1
  have hlarge' : 2 * h.D < (parityClass p true).card := by omega
  obtain ⟨g, hnormal, hpreserve⟩ := exists_normalizing_switch G f p h hregion' hsmall hlarge'
  let h' : MixedData G (switched f g) p := switchMixedData G f p h g
  refine ⟨{
    parity := p
    signs := switched f g
    data := h'
    D_eq := hDeq
    M_eq := hMeq
    minority := hminority
    small := hsmall
    large := hlarge
    normal := ?_
    triangles := ?_ }⟩
  · intro a b hab hp
    rcases hp with hpa | hpb
    · exact hnormal a b hpa hab
    · rw [h'.symmetric a b]
      exact hnormal b a hpb hab.symm
  · intro a b c hab hac hbc
    rw [hpreserve a b c]
    simpa only [badBit, parity_triangleBit_eq_fractional_triangleBit] using
      triangle_sum_of_normal_form G ell p f hform a b c hab hac hbc

/-- In the four-element ring, an even element different from two is zero. -/
theorem even_not_two_zero : ∀ z : ZMod 4, 2 * z = 0 → z ≠ 2 → z = 0 := by decide

omit [DecidableEq V] in
/-- A nonzero target on an even-degree graph supplies the nonzero triangle
required by the recognition theorem; it need not be assumed separately. -/
theorem nonzero_target_has_bad_triangle [LinearOrder V]
    (D : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hdense : 4 * D < Fintype.card V)
    (ell : V → V → ZMod 4) (hEven : TriangleEven G ell)
    (heven : ∀ v : V, Even (G.degree v))
    (hnonzero : graphTarget G ell ≠ 0) :
    ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
      ell u v + ell u w + ell v w = 2 := by
  by_contra hn
  have hz : DLP.S11Transport.TriangleZero G ell := by
    intro u v w huv huw hvw
    apply even_not_two_zero _ (hEven u v w huv huw hvw)
    intro hh
    exact hn ⟨u, v, w, huv, huw, hvw, hh⟩
  have htransfer := same_triangle_sums_same_graphTarget G D hD hdense heven
    ell (fun _ _ => 0) (by
      intro u v w huv huw hvw
      simpa using hz u v w huv huw hvw)
  apply hnonzero
  calc
    graphTarget G ell = graphTarget G (fun _ _ => (0 : ZMod 4)) := htransfer
    _ = 0 := by simp [graphTarget]

/-- The canonical Lee potential has exactly twice the indicated Lee bit. -/
theorem canonical_triangle_sum_of_bit (i j k : Fin 4) (b : Bool)
    (hb : b = true ↔ k = leeCompletion i j) :
    (leeWeight i j : ZMod 4) + (leeWeight i k : ZMod 4) +
      (leeWeight j k : ZMod 4) = 2 * bit4 b := by
  rw [← Int.cast_add, ← Int.cast_add, leeWeight_completion]
  cases b <;> simp_all [bit4]

/-- Full mixed-host Lee recognition from the original potential. Neither
the four classes nor their size bounds nor their triangle pattern is an
input hypothesis. The original density and bad-completion budgets survive
unchanged. -/
theorem exists_lee_data_of_actual_potential
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hregion : 3 * M + 6 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hbad : ∀ u v, G.Adj u v → (potentialBadNeighbors G ell u v).card ≤ M)
    (hwitness : ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
      ell u v + ell u w + ell v w = 2) :
    ∃ colour : V → Fin 4, ∃ L : LeeData G colour,
      L.D = D ∧ L.M = M ∧
      ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w →
        ell u v + ell u w + ell v w =
          (leeWeight (colour u) (colour v) : ZMod 4) +
          (leeWeight (colour u) (colour w) : ZMod 4) +
          (leeWeight (colour v) (colour w) : ZMod 4) := by
  obtain ⟨N⟩ := exists_normalized_potential G D M hD hregion ell hSymm hEven hbad hwitness
  have hregion' : 3 * N.data.M + 6 * N.data.D < Fintype.card V := by
    rw [N.D_eq, N.M_eq]
    exact hregion
  have hlarge : 2 * N.data.D < (parityClass N.parity true).card := by
    have hh := N.large
    omega
  obtain ⟨colour, L, hLD, hLM, _, hbit⟩ := exists_lee_colouring G N.signs N.parity N.data
    hregion' N.minority N.small hlarge N.normal
  refine ⟨colour, L, hLD.trans N.D_eq, hLM.trans N.M_eq, ?_⟩
  intro u v w huv huw hvw
  exact (N.triangles u v w huv huw hvw).trans
    (canonical_triangle_sum_of_bit (colour u) (colour v) (colour w)
      (badBit N.signs N.parity u v w) (hbit u v w huv huw hvw)).symm

/-- The mixed density inequality for an actual nontrivial triangle-even
potential, with no supplied Lee recognition. -/
theorem mixed_necessary_boundary
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hregion : 3 * M + 6 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hbad : ∀ u v, G.Adj u v → (potentialBadNeighbors G ell u v).card ≤ M)
    (hwitness : ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧
      ell u v + ell u w + ell v w = 2) :
    Fintype.card V ≤ 2 * D + 4 * M := by
  obtain ⟨colour, L, hLD, hLM, _⟩ :=
    exists_lee_data_of_actual_potential G D M hD hregion ell hSymm hEven hbad hwitness
  have hh := necessary_mixed_boundary G colour L
  simpa only [hLD, hLM] using hh

/-- A nonzero target makes the original mixed density inequality strict.
Recognition and the required nonzero triangle are both proved internally. -/
theorem mixed_strict_boundary_of_nonzero_target [LinearOrder V]
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hregion : 3 * M + 6 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hbad : ∀ u v, G.Adj u v → (potentialBadNeighbors G ell u v).card ≤ M)
    (heven : ∀ v : V, Even (G.degree v))
    (hnonzero : graphTarget G ell ≠ 0) :
    Fintype.card V < 2 * D + 4 * M := by
  have hwitness := nonzero_target_has_bad_triangle G D hD (by omega) ell hEven heven hnonzero
  obtain ⟨colour, L, hLD, hLM, hSame⟩ :=
    exists_lee_data_of_actual_potential G D M hD hregion ell hSymm hEven hbad hwitness
  have hh := mixed_boundary_strict_of_nonzero_target G colour L heven ell hSame hnonzero
  simpa only [hLD, hLM] using hh

/-- The integral lower bound inside the mixed region, without supplied
colour classes or a supplied nonzero triangle witness. -/
theorem integral_lower_bound_in_mixed_region [LinearOrder V]
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (hregion : 3 * M + 6 * D < Fintype.card V)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hbad : ∀ u v, G.Adj u v → (potentialBadNeighbors G ell u v).card ≤ M)
    (heven : ∀ v : V, Even (G.degree v))
    (hnonzero : graphTarget G ell ≠ 0)
    (t r : ℕ) (ht : 2 ≤ t)
    (hn : Fintype.card V = 4 * t * r) (hbudget : D ≤ 4 * r) :
    (t - 2) * r + 1 ≤ M := by
  have hs := mixed_strict_boundary_of_nonzero_target G D M hD hregion ell hSymm hEven hbad
    heven hnonzero
  have hprod : (t - 2 + 2) * r = t * r :=
    congrArg (fun k : ℕ => k * r) (Nat.sub_add_cancel ht)
  nlinarith

/-- S11's lower bound from the original finite graph potential. No mixed
region, Lee representation or nonzero triangle is assumed: a putative
counterexample to the bound itself falls inside the certified mixed region.
The direction needs only even graph degrees, not divisibility of the edge
count by three. -/
theorem integral_lower_bound [LinearOrder V]
    (D M : ℕ) (hD : ∀ u : V, (closedMissing G u).card ≤ D)
    (ell : V → V → ZMod 4)
    (hSymm : ∀ u v, G.Adj u v → ell u v = ell v u)
    (hEven : TriangleEven G ell)
    (hbad : ∀ u v, G.Adj u v → (potentialBadNeighbors G ell u v).card ≤ M)
    (heven : ∀ v : V, Even (G.degree v))
    (hnonzero : graphTarget G ell ≠ 0)
    (t r : ℕ) (ht : 19 ≤ t) (hr : 1 ≤ r)
    (hn : Fintype.card V = 4 * t * r) (hbudget : D ≤ 4 * r) :
    (t - 2) * r + 1 ≤ M := by
  by_contra hcounter
  have hM : M ≤ (t - 2) * r := by omega
  have ht2 : 2 ≤ t := by omega
  have hprod : (t - 2 + 2) * r = t * r :=
    congrArg (fun k : ℕ => k * r) (Nat.sub_add_cancel ht2)
  have htr : 19 * r ≤ t * r := Nat.mul_le_mul_right r ht
  have hregion : 3 * M + 6 * D < Fintype.card V := by nlinarith
  exact hcounter (integral_lower_bound_in_mixed_region G D M hD hregion ell hSymm hEven hbad
    heven hnonzero t r ht2 hn hbudget)

end DLP.S10MixedRigidity
