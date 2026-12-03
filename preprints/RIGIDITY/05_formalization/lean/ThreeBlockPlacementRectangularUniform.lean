import ThreeBlockPlacementRectangularAtCut

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- A bounded family of cuts suffices for all aspect ratios. The hole
tolerance and the lower size threshold are fixed before the two cells
and their integer ledger are given. -/
theorem reserve_realize_rectangle_uniform (q : ℕ) {W C₀ Q : ℝ}
    (hq : 0 < q) (hW : 0 ≤ W) (hC₀ : 0 ≤ C₀) (hQ : 0 ≤ Q) :
    ∃ B₀ ≥ 1, ∃ α > 0, ∃ m₀ : ℕ, ∀ B ≥ B₀,
      ∀ {X Y L : Type*} [Fintype X] [Fintype Y] [Fintype L],
      m₀ ≤ Fintype.card X → 0 < Fintype.card X → Fintype.card X ≤ Fintype.card Y →
      ∀ (D : ReservePairLedger X Y L) (old : Finset (X × Y)) (hx hy : ℕ)
        (R U : ℝ),
        (∀ r c, D.live r c ↔ (r,c) ∉ old) →
        Fintype.card D.labels ≤ q →
        (∀ r, (placementPartners old Prod.snd Prod.fst r).card ≤ hx) →
        (∀ c, (placementPartners old Prod.fst Prod.snd c).card ≤ hy) →
        (hx : ℝ)/Fintype.card Y ≤ α → (hy : ℝ)/Fintype.card X ≤ α →
        (hx : ℝ)+hy ≤ U+Q*Fintype.card X → U ≤ C₀*R →
        0 ≤ U → B*(W+1) ≤ R →
        (∀ l, R*Fintype.card X ≤ (D.mass l : ℝ)) →
        (∀ r l, |(D.left r l : ℝ)-D.base l*Fintype.card Y| ≤ W) →
        (∀ c l, |(D.right c l : ℝ)-D.base l*Fintype.card X| ≤ W) →
        ∃ γ > 0, ∃ (pieces : List (Finset (X × Y))) (E : ReservePairLedger X Y D.labels)
          (A : X → Y → Option E.labels),
          List.Forall₂ (fun l P => P.card = D.mass l ∧
            (∀ r, (placementPartners P Prod.snd Prod.fst r).card = D.left r l) ∧
            (∀ c, (placementPartners P Prod.fst Prod.snd c).card = D.right c l))
            (reserveSortedLabels (univ.filter (fun l => D.base l < γ)) D.mass) pieces ∧
          pieces.Pairwise Disjoint ∧ (∀ P ∈ pieces, Disjoint P old) ∧
          (∀ l, l ∈ E.labels ↔ γ ≤ D.base l) ∧
          (∀ r c, (A r c).isSome ↔ (r,c) ∉ old ∪ reserveSparseUnion pieces) ∧
          (∀ l : E.labels, E.mass l = D.mass l.1) ∧
          (∀ r (l : E.labels), reserveRowCount A r l = D.left r l.1) ∧
          (∀ c (l : E.labels), reserveColumnCount A c l = D.right c l.1) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  obtain ⟨B₀,hB₀,α₀,τ₀,mSwitch,hα₀,hτ₀,_,hBudget⟩ :=
    reserve_choose_sparse_rectangle_budget hW hq'.le hC₀ hQ
  let Upper := {z : ℝ // 0 < z ∧ z ≤ 1}
  choose δ hδ threshold hReal using fun z : Upper => reserve_realize_rectangle_at_cut q z.2 hW
  let upper (r : ℝ) (hr : 0 < r) : Upper :=
    ⟨min r 1,lt_min hr zero_lt_one,min_le_right _ _⟩
  let tolerance (r : ℝ) : ℝ :=
    if hr : 0 < r then min τ₀ (δ (upper r hr)/(4*q)) else τ₀
  have hTol (r : ℝ) (hr : 0 < r) : 0 < tolerance r := by
    simp only [tolerance,dite_eq_left hr]
    exact lt_min hτ₀ (div_pos (hδ _) (by positivity))
  have hStart : 0 < (1 : ℝ)/(2*q) := by positivity
  obtain ⟨a,ha,hAnti,hPos,hStep⟩ := reserve_choose_density_gaps hStart tolerance hTol
  have hLeStart (i : ℕ) : a i ≤ 1/(2*(q : ℝ)) := by
    rw [← ha]
    exact hAnti.antitone (Nat.zero_le _)
  have hLe (i : ℕ) : a i ≤ 1 := (hLeStart i).trans
    ((div_le_iff₀ (by positivity)).2 (by linarith only [hq₁]))
  let z (i : ℕ) : Upper := ⟨a i,hPos i,hLe i⟩
  have hStep' (i : ℕ) :
      a (i+1) ≤ τ₀ ∧ a (i+1) ≤ δ (z i)/(4*q) := by
    have he : upper (a i) (hPos i) = z i := Subtype.ext (min_eq_left (hLe i))
    have h := hStep i
    simp only [tolerance,dite_eq_left (hPos i),he,le_min_iff] at h
    exact h
  let s := range (q+1)
  have hs : s.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  let α := min (min α₀ (1/2)) (s.inf' hs (fun i => δ (z i)/4))
  have hα : 0 < α := by
    unfold α
    refine lt_min (lt_min hα₀ (by norm_num)) ?_
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (hδ (z i)) (by norm_num)
  let m₀ := max ⌈mSwitch⌉₊ (s.sup fun i => max (threshold (z i)) ⌈4*q*W/δ (z i)⌉₊)
  refine ⟨B₀,hB₀,α,hα,m₀,?_⟩
  intro B hB X Y L _ _ _ hSize hX hXY D old hx hy R U
    hLive hLabels hHX hHY hRelX hRelY hSum hU hU₀ hR hMass hWidthX hWidthY
  have hY := hX.trans_le hXY
  have hm : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr hX
  have hN : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr hY
  have hAlphaHalf : α ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hRows (r : X) :
      (Fintype.card Y : ℝ)-(univ.filter (D.live r)).card ≤ (Fintype.card Y : ℝ)/2 := by
    have he : (univ.filter (D.live r)).card = (univ.filter (fun c : Y => (r,c) ∉ old)).card := by
      congr 1
      ext c
      simp only [mem_filter,mem_univ,true_and]
      exact hLive r c
    have hEq : ((univ.filter (D.live r)).card : ℝ) +
        (placementPartners old Prod.snd Prod.fst r).card = Fintype.card Y := by
      exact_mod_cast (show (univ.filter (D.live r)).card +
        (placementPartners old Prod.snd Prod.fst r).card = Fintype.card Y by
          rw [he]
          convert reserve_sparse_live_row old r using 3
          ext c
          simp only [mem_filter,mem_univ,true_and])
    have hHoles : ((placementPartners old Prod.snd Prod.fst r).card : ℝ) ≤ hx := Nat.cast_le.mpr (hHX r)
    have hh := (div_le_iff₀ hN).1 (hRelX.trans hAlphaHalf)
    linarith only [hEq,hHoles,hh]
  have hLabelCard : D.labels.card ≤ q := (Fintype.card_coe _).symm.trans_le hLabels
  obtain ⟨l,hl⟩ := reserve_pair_exists_dense_label D q hX hY hLabelCard hRows
  obtain ⟨i,hi,hGap⟩ := reserve_classify_pair_rates (univ : Finset D.labels) D.base a hAnti
  have his : i ∈ s := mem_range.mpr (hi.trans_le (by simpa only [card_univ] using Nat.succ_le_succ hLabels))
  have hSize' : max (threshold (z i)) ⌈4*q*W/δ (z i)⌉₊ ≤ Fintype.card X :=
    (le_sup his).trans ((le_max_right _ _).trans hSize)
  have hM : 4*q*W/δ (z i) ≤ (Fintype.card X : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hSize'))
  have hErr : (q : ℝ)*W/Fintype.card X ≤ δ (z i)/4 := by
    apply (div_le_iff₀ hm).2
    have h := (div_le_iff₀ (hδ (z i))).1 hM
    linarith only [h]
  have hCutErr : (q : ℝ)*a (i+1) ≤ δ (z i)/4 := by
    have h := (le_div_iff₀ (show 0 < (4 : ℝ)*q by positivity)).1 (hStep' i).2
    linarith only [h]
  have hα' : α ≤ δ (z i)/4 := (min_le_right _ _).trans (inf'_le _ his)
  have hRepair : α+q*a (i+1)+q*W/Fintype.card X ≤ δ (z i) := by
    linarith only [hα',hCutErr,hErr,hδ (z i)]
  have hMs : mSwitch ≤ (Fintype.card X : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hSize))
  have hSwitch := hBudget α (a (i+1)) (Fintype.card X)
    ((min_le_left _ _).trans (min_le_left _ _)) (hStep' i).1 hMs
  have hDiv : Q/B ≤ Q/B₀ := div_le_div_of_nonneg_left hQ (zero_lt_one.trans_le hB₀) hB
  refine ⟨a i,hPos i,?_⟩
  exact hReal (z i) ((le_max_left _ _).trans hSize') hX hXY D old hx hy R B U C₀ Q α (a (i+1))
    hLive hLabels hHX hHY hRelX hRelY hSum hU hU₀ hC₀ hQ (hB₀.trans hB) hR (hPos _).le hMass
    (fun l => hGap l (mem_univ _)) ⟨l,(hLeStart i).trans hl⟩ hWidthX hWidthY hRepair
    (by linarith only [hDiv,hSwitch])

#print axioms reserve_realize_rectangle_uniform

end

end DLP.PaperC
