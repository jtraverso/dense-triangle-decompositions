import ThreeBlockPlacementCompleteCurrentGroup
import ThreeBlockPlacementCrossGroup
import ThreeBlockPlacementFixedGroup
import ThreeBlockPlacementStarGroup
import ThreeBlockPlacementGroupLedgerFinish
import ThreeBlockPlacementGroupSplit

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

/-- The post-low realization statement at specific thresholds. -/
def PlacementPostLowGroupAt {C J : Type} [Fintype C] [LinearOrder C] [Fintype J]
    (q W F₀ B : ℕ) (current : Finset C) (Fₛ : Set (Multiset (PlacementScaleCell current)))
    (η γ θ ε₀ τ₀ m₀ : ℝ) (N₀ : ℕ) : Prop :=
        ∀ {V I : Type} [Fintype V] {cell : V → C}, Fintype.card J ≤ q →
          ∀ (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
            (active : Finset C) (demand : J → PlacementDemand cell) (E : ℕ) (ε τ m : ℝ),
            let n := Fintype.card (PlacementScaleVertex cell current)
            let size (x : C) := (Fintype.card (ReserveFibre cell x) : ℝ)
            let R := (B : ℝ)*(E+F₀+W+1)
            let available := edges H \ used
            let bulk (i : J) := ∀ x, (demand i).Contains x → x ∈ current
            let later (i : J) := ∀ x ∈ current, ¬ (demand i).Contains x
            0 < n → N₀ ≤ n → 0 ≤ ε → ε ≤ ε₀ → 0 ≤ τ → τ ≤ τ₀ → m₀ ≤ m → (E : ℝ) ≤ ε*m →
            current ⊆ active → (∀ x ∈ active, m ≤ size x) →
            (∀ x y, x ∈ active → y ∈ active → x < y → size x ≤ size y) →
            (∀ x ∈ current, ∀ y ∈ active, y ∉ current → x < y) →
            (∀ x : PlacementScaleCell current, η*n ≤ size x.1) →
            (∀ x ∈ active, x ∉ current → (n : ℝ) ≤ ε*size x) →
            (∀ i x, (demand i).Contains x → x ∈ active) →
            (∀ i, (demand i).Allows H F) →
            (∀ i, bulk i ∨ (demand i).isCurrentFixed current ∨ (demand i).isCurrentStar current ∨ later i) →
            (∀ i, (demand i).isCurrentFixed current → (demand i).y < (demand i).z) →
            (∀ i, ¬ bulk i → ¬ later i → R*(demand i).minCellSize size ≤ (demand i).count) →
            (∀ i u, (demand i).Contains (cell u) →
              |((demand i).degree u : ℝ)-(demand i).count/size (cell u)| ≤ W) →
            (∀ u x, placementDirectedDegree cell available u x = ∑ i, (demand i).directedLoad u x) →
            (∀ u x, cell u ∈ current → x ∈ current →
              (placementDirectedDegree cell used u x : ℝ) ≤ E+F₀+q*(R+τ*m+W)) →
            (∀ u x, cell u ∈ active → x ∈ active →
              ((cell u ∈ current ∧ x ∉ current) ∨ (cell u ∉ current ∧ x ∈ current)) →
              placementDirectedDegree cell used u x ≤ E+F₀+q*(B*(E+F₀+W+1)+W)) →
            (∀ u x, cell u ∈ active → x ∈ active → cell u ∉ current → x ∉ current →
              (placementDirectedDegree cell used u x : ℝ) ≤ E+F₀+q*(ε*R+W)) →
            placementBulkFaces (placementScaleBulkDemand demand bulk current (fun i hi => hi))
              (fun _ => True) = Fₛ →
            (∀ i, bulk i → θ*(n : ℝ)^2 ≤ (demand i).count) →
            (∀ x y, SupportsPair (placementBulkFaces demand bulk) x y → γ ≤ placementBulkDensity demand bulk x y) →
            ∃ (spent : Finset (Sym2 V)) (D : Finset (Finset V)), spent ⊆ available ∧
              IsDecomposition H F spent D ∧
              (∀ u x, placementDirectedDegree cell (available \ spent) u x =
                ∑ i ∈ univ.filter later, (demand i).directedLoad u x) ∧
              ∀ u x, placementDirectedDegree cell available u x =
                placementDirectedDegree cell spent u x + ∑ i ∈ univ.filter later, (demand i).directedLoad u x

set_option maxHeartbeats 3000000 in
/-- Realize all remaining types meeting the current group. The exact
residual is indexed by the original types using only later cells.
The cutoff multiplier is chosen before the two density cutoffs. -/
theorem placement_complete_post_low_group (q W F₀ : ℕ) (hq : 0 < q)
    {η : ℝ} (hη : 0 < η ∧ η ≤ 1) :
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
      ∀ {C J : Type} [Fintype C] [LinearOrder C] [Fintype J]
        (current : Finset C) (Fₛ : Set (Multiset (PlacementScaleCell current))) {γ θ : ℝ},
        (0 < γ ∧ γ ≤ 1) → 0 < θ →
      ∃ ε₀ > 0, ∃ τ₀ > 0, ∃ m₀ > 0, ∃ N₀ : ℕ,
        PlacementPostLowGroupAt (J := J) q W F₀ B current Fₛ η γ θ ε₀ τ₀ m₀ N₀ := by
  let K := 1/η
  have hK : 0 ≤ K := div_nonneg zero_le_one hη.1.le
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hF₀ : (0 : ℝ) ≤ F₀ := Nat.cast_nonneg _
  obtain ⟨crossB,hCrossB,hCross⟩ := placement_cross_partitions_after_fixed q hq hW hF₀ hK
  let B₀ := max ⌈crossB⌉₊ (max ((16*q+1)*(q*W+1)) (4*(4*q+3)))
  have hB₀ : 1 ≤ B₀ := by dsimp only [B₀]; omega
  refine ⟨B₀,hB₀,?_⟩
  intro B hB C J _ _ _ current Fₛ γ θ hγ hθ
  have hB₁ := hB₀.trans hB
  have hBc : crossB ≤ (B : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hB))
  have hBr : (16*(q : ℝ)+1)*((q : ℝ)*W+1) ≤ B := by
    exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hB) : (16*q+1)*(q*W+1) ≤ B)
  have hBs : 4*(4*(q : ℝ)+3) ≤ B := by
    exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hB) : 4*(4*q+3) ≤ B)
  obtain ⟨εc,hεc,mc,hParts⟩ := hCross B hBc
  obtain ⟨εr,hεr,τ₀,hτ₀,mr,hmr,N₀,hReserve⟩ :=
    placement_complete_current_reserve_from_records (J := J) q hq current Fₛ hη hγ hθ hW hF₀ hBr
  obtain ⟨mf,εf,hmf,hεf,hBudget⟩ :=
    placement_choose_two_current_budget hW hF₀ hq'.le (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
  let εs := 1/(16*(q : ℝ))
  let ε₀ := min εr (min εc (min εf εs))
  let m₀ := max mr (max mc mf)
  refine ⟨ε₀,lt_min hεr (lt_min hεc (lt_min hεf (by dsimp only [εs]; positivity))),
    τ₀,hτ₀,m₀,hmr.trans_le (le_max_left _ _),N₀,?_⟩
  unfold PlacementPostLowGroupAt
  intro V I _ cell hJ H F used active demand E ε τ m n size R available bulk later hn hN
    hε hε₀ hτ hτ₀ hm hEarly hCurrent hSize hOrder hFirst hFraction hSep hActive hAllow hClass hFixedOrder
    hHigh hWidth hLoad hUsedInternal hUsedCross hUsedLater hFaces hLower hDense
  have hm' := hmr.trans_le ((le_max_left _ _).trans hm)
  have hNonempty (i : J) (x : C) (hx : (demand i).Contains x) : Nonempty (ReserveFibre cell x) :=
    Fintype.card_pos_iff.mp (Nat.cast_pos.mp (hm'.trans_le (hSize x (hActive i x hx))))
  have hεr' := hε₀.trans (min_le_left _ _)
  have hεc' := hε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεf' := hε₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεs' := hε₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hMin (i : J) (x : C) (hx : (demand i).Contains x)
      (hLeast : ∀ y, (demand i).Contains y → size x ≤ size y) : (demand i).minCellSize size = size x :=
    le_antisymm ((demand i).min_cell_size_le size x hx)
      (le_min (hLeast _ (Or.inl rfl)) (le_min (hLeast _ (Or.inr (Or.inl rfl))) (hLeast _ (Or.inr (Or.inr rfl)))))
  have hCrossHigh (i : J) (x y : C) (hx : x ∈ current) (hy : y ∉ current)
      (hxy : (demand i).Contains x ∧ (demand i).Contains y)
      (hLeast : ∀ z, (demand i).Contains z → size x ≤ size z) : R*size x ≤ (demand i).count := by
    rw [← hMin i x hxy.1 hLeast]
    exact hHigh i (fun h => hy (h _ hxy.2)) (fun h => h _ hx hxy.1)
  have hPairHigh (p : placementCurrentPairs current demand) (i : J)
      (hi : i ∈ placementPairTypes demand p.1.1 p.1.2) (hb : ¬ bulk i) : R*size p.1.1 ≤ (demand i).count := by
    obtain ⟨⟨hx,hy⟩,hxy,_⟩ := (placement_mem_current_pairs current demand _ _).mp p.2
    have hCont := (placement_mem_pair_types _ _ _ _).mp hi
    rcases hClass i with h | hFixed | hStar | hLater
    · exact (hb h).elim
    · have hEnds (z : C) (hz : z ∈ current) (hcz : (demand i).Contains z) :
          z = (demand i).y ∨ z = (demand i).z := by
        rcases hcz with he | he | he
        · exact (hFixed.1 (he.symm ▸ hz)).elim
        · exact Or.inl he.symm
        · exact Or.inr he.symm
      have hY : p.1.1 = (demand i).y := by
        rcases hEnds _ hx hCont.1 with he | he
        · exact he
        · rcases hEnds _ hy hCont.2 with he' | he'
          · exact ((hFixedOrder i hFixed).asymm (he ▸ he' ▸ hxy)).elim
          · exact (hxy.ne (he.trans he'.symm)).elim
      apply hCrossHigh i p.1.1 (demand i).x hx hFixed.1 ⟨hCont.1,Or.inl rfl⟩
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact hOrder _ _ (hCurrent hx) (hActive i _ (Or.inl rfl)) (hFirst _ hx _ (hActive i _ (Or.inl rfl)) hFixed.1)
      · rw [hY]
      · exact hOrder _ _ (hCurrent hx) (hActive i _ (Or.inr (Or.inr rfl))) (hY.symm ▸ hFixedOrder i hFixed)
    · have hOnly (z : C) (hz : z ∈ current) (hz' : (demand i).Contains z) : z = (demand i).x := by
        rcases hz' with he | he | he
        · exact he.symm
        · exact (hStar.2.1 (he.symm ▸ hz)).elim
        · exact (hStar.2.2 (he.symm ▸ hz)).elim
      exact (hxy.ne ((hOnly _ hx hCont.1).trans (hOnly _ hy hCont.2).symm)).elim
    · exact (hLater _ hx hCont.1).elim
  obtain ⟨parts,reserve,D₃,hD₃,hReserveSub,hReserveLoads,hProtect⟩ :=
    hReserve hJ hn hN hFraction H F used demand bulk (fun _ hi => hi) E ε τ m hLoad hFaces hAllow hNonempty
      hLower hDense (Nat.cast_nonneg E) hε hεr' hτ hτ₀ ((le_max_left _ _).trans hm) hEarly
      (fun x hx => hSize x (hCurrent hx))
      (fun x y hx hy hlt => Nat.cast_le.mp (hOrder x y (hCurrent hx) (hCurrent hy) hlt))
      hUsedInternal hPairHigh hWidth
  have hFixedCount (i : J) (hi : (demand i).isCurrentFixed current) : R*m ≤ (demand i).count := by
    have hMem := placement_fixed_pair_mem_current_pairs current demand i hi.2.1 hi.2.2 (hFixedOrder i hi)
    have hp := hPairHigh ⟨_,hMem⟩ i ((placement_mem_pair_types _ _ _ _).mpr
      ⟨Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩) (fun hb => hi.1 (hb _ (Or.inl rfl)))
    exact (mul_le_mul_of_nonneg_left (hSize _ (hCurrent hi.2.1)) hR).trans hp
  obtain ⟨fixedIds,D₁,hFixedIds,hFixedMem,hD₁,hFree₁,hFixedProtect,hLoad₁,hProfile⟩ :=
    placement_pack_current_fixed H F active current demand bulk used E F₀ q W B hJ hB₁ hm' hEarly
      (hBudget _ _ (((le_max_right _ _).trans (le_max_right _ _)).trans hm) hεf')
      hSize hActive hAllow (fun _ hi => hi) hWidth hFixedOrder hUsedCross
      (fun x hx => Nat.cast_le.mpr (placement_scale_fibre_card_le (cell := cell) current ⟨x,hx⟩)) hSep hFixedCount parts
  let fixed := D₁.biUnion triEdges
  let afterFixed (i : {i // i ∉ fixedIds}) := demand i.1
  let size₀ (x : C) := @Fintype.card (ReserveFibre cell x)
    (@Subtype.fintype V (fun v => cell v = x) (fun v => Classical.propDecidable (cell v = x)) _)
  let order₀ := (@filter V (fun v => cell v ∈ current)
    (fun v => @Finset.decidableMem C (fun a b => Classical.propDecidable (a = b)) (cell v) current) univ).card
  have hSize₀ (x : C) : size₀ x = Fintype.card (ReserveFibre cell x) :=
    congrArg (fun t : Fintype (ReserveFibre cell x) => @Fintype.card _ t) (Subsingleton.elim _ _)
  have hOrder₀ : order₀ = ((univ : Finset V).filter (fun v => cell v ∈ current)).card := by
    apply congrArg Finset.card
    ext v
    simp only [mem_filter]
  have hM : order₀ = n := hOrder₀.trans (placement_scale_order (cell := cell) current).symm
  obtain ⟨hAfterFixed,hOpposite,⟨crossParts⟩⟩ := hParts H F used active current demand bulk fixedIds hFixedIds D₁ E ε
    (Nat.cast_nonneg _) hε hεc' hJ hD₁ hFree₁ hLoad hLoad₁ (fun i hi => ((hFixedMem i).mp hi).2)
    hAllow hNonempty (fun _ hi => hi) (by
      intro x hx
      change mc ≤ size₀ x ∧ (E : ℝ) ≤ ε*size₀ x ∧ (order₀ : ℝ) ≤ K*size₀ x
      have hs := hSize x (hCurrent hx)
      have hCard : mc ≤ Fintype.card (ReserveFibre cell x) := Nat.cast_le.mp
        ((((le_max_left _ _).trans (le_max_right _ _)).trans hm).trans hs)
      have hMass : (n : ℝ) ≤ K*size x := by
        dsimp only [K]
        rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hη.1,mul_comm]
        exact hFraction ⟨x,hx⟩
      rw [hSize₀,hM]
      exact ⟨hCard,hEarly.trans (mul_le_mul_of_nonneg_left hs hε),hMass⟩)
    (by
      intro x y hx hy hy'
      change size₀ x ≤ size₀ y
      simpa only [hSize₀] using (Nat.cast_le.mp (hOrder x y (hCurrent hx) hy (hFirst x hx y hy hy'))))
    (by
      intro y hy hy'
      change (order₀ : ℝ) ≤ ε*size₀ y
      simpa only [hM,hSize₀] using hSep y hy hy')
    (by
      intro x y hx hy hy' u z hz
      have hActiveU : cell u ∈ active := hz.elim (fun h => h.1.symm ▸ hCurrent hx) (fun h => h.1.symm ▸ hy)
      have hActiveZ : z ∈ active := hz.elim (fun h => h.2.symm ▸ hy) (fun h => h.2.symm ▸ hCurrent hx)
      have hCross : (cell u ∈ current ∧ z ∉ current) ∨ (cell u ∉ current ∧ z ∈ current) :=
        hz.elim (fun h => Or.inl ⟨h.1.symm ▸ hx,h.2.symm ▸ hy'⟩) (fun h => Or.inr ⟨h.1.symm ▸ hy',h.2.symm ▸ hx⟩)
      exact_mod_cast hUsedCross u z hActiveU hActiveZ hCross)
    (by
      intro x y hx _ hy' u z hz
      change _ ≤ (size₀ x : ℝ)*order₀/size₀ (cell u)+q*W
      simpa only [hSize₀,hOrder₀] using hProfile x y hx hy' u z hz)
    (by
      intro p i hi
      obtain ⟨hx,hy⟩ := mem_product.mp p.2
      have hy' : p.1.2 ∉ current := (show p.1.2 ∈ active ∧ p.1.2 ∉ current by
        simpa only [mem_sdiff] using hy).2
      have hCont := (placement_mem_pair_types _ _ _ _).mp ((placement_pair_types_after_ids demand fixedIds _ _ i).mp hi)
      rcases hClass i.1 with hb | hf | hs | hl
      · exact (hy' (hb _ hCont.2)).elim
      · exact (i.2 ((hFixedMem i.1).mpr hf)).elim
      · have he : p.1.1 = (demand i.1).x := by
          rcases hCont.1 with he | he | he
          · exact he.symm
          · exact (hs.2.1 (he.symm ▸ hx)).elim
          · exact (hs.2.2 (he.symm ▸ hx)).elim
        change R*size₀ p.1.1 ≤ (demand i.1).count
        rw [hSize₀]
        exact hCrossHigh i.1 _ _ hx hy' hCont (fun z hz => by
          rcases hz with rfl | rfl | rfl
          · rw [he]
          · exact hOrder _ _ (hCurrent hx) (hActive i.1 _ (Or.inr (Or.inl rfl)))
              (hFirst _ hx _ (hActive i.1 _ (Or.inr (Or.inl rfl))) hs.2.1)
          · exact hOrder _ _ (hCurrent hx) (hActive i.1 _ (Or.inr (Or.inr rfl)))
              (hFirst _ hx _ (hActive i.1 _ (Or.inr (Or.inr rfl))) hs.2.2))
      · exact (hl _ hx hCont.1).elim)
    (by intro i u hu; change |((demand i).degree u : ℝ)-(demand i).count/size₀ (cell u)| ≤ W
        simpa only [hSize₀] using hWidth i u hu)
  have hJ' : Fintype.card {i // i ∉ fixedIds} ≤ q :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans hJ
  have hStarCut : 4*(4*(q : ℝ)+3)*((E : ℝ)+F₀+W+1) ≤ R :=
    mul_le_mul_of_nonneg_right hBs (by positivity)
  have hεSmall : 2*(q : ℝ)*ε ≤ 1/8 := by
    have he := (le_div_iff₀ (show 0 < 16*(q : ℝ) by positivity)).mp hεs'
    linarith only [he]
  obtain ⟨starIds,D₂,hStarIds,hStarMem,hD₂,hFree₂,hStarsOutside,hLoad₂⟩ :=
    placement_pack_current_stars H F active current afterFixed (fun i => bulk i.1) (used ∪ fixed)
      q (H := (E : ℝ)+F₀) hq hJ' hm' (by positivity) hW hε hεSmall hStarCut
      hFirst hSize (fun i => hAllow i.1) (fun i => hActive i.1) (fun _ hi => hi) (fun i => hWidth i.1)
      (by
        intro i hs
        refine (le_div_iff₀ (hm'.trans_le (hSize _ (hActive i.1 _ (Or.inl rfl))))).mpr ?_
        exact hCrossHigh i.1 _ _ hs.1 hs.2.1 ⟨Or.inl rfl,Or.inr (Or.inl rfl)⟩ (fun z hz => by
          rcases hz with rfl | rfl | rfl
          · exact le_rfl
          · exact hOrder _ _ (hCurrent hs.1) (hActive i.1 _ (Or.inr (Or.inl rfl)))
              (hFirst _ hs.1 _ (hActive i.1 _ (Or.inr (Or.inl rfl))) hs.2.1)
          · exact hOrder _ _ (hCurrent hs.1) (hActive i.1 _ (Or.inr (Or.inr rfl)))
              (hFirst _ hs.1 _ (hActive i.1 _ (Or.inr (Or.inr rfl))) hs.2.2)))
      (fun x hx y hy hy' => (Nat.cast_le.mpr (placement_scale_fibre_card_le (cell := cell) current ⟨x,hx⟩)).trans
        (hSep y hy hy'))
      (fun u x hu hx hu' hx' => by rw [hOpposite u x hu' hx']; exact hUsedLater u x hu hx hu' hx')
      (fun p => crossParts ⟨p.1,by simpa only [mem_product,mem_sdiff] using p.2⟩)
  let Rest := {i : {i // i ∉ fixedIds} // i ∉ starIds}
  let Ready := {i : Rest // ¬ bulk i.1.1}
  have hLater (i : Ready) : later i.1.1.1 := by
    rcases hClass i.1.1.1 with h | h | h | h
    · exact (i.2 h).elim
    · exact (i.1.1.2 ((hFixedMem _).mpr h)).elim
    · exact (i.1.2 ((hStarMem _).mpr h)).elim
    · exact h
  have hNoFixed (i : J) (hi : i ∈ fixedIds) : ¬ bulk i :=
    fun h => ((hFixedMem i).mp hi).1 (h _ (Or.inl rfl))
  have hNoStar (i : {i // i ∉ fixedIds}) (hi : i ∈ starIds) : ¬ bulk i.1 :=
    fun h => ((hStarMem i).mp hi).2.1 (h _ (Or.inr (Or.inl rfl)))
  obtain ⟨hSub,hD,hResidual,hDegree⟩ := placement_finish_group_from_type_records H F current demand bulk
    used reserve fixedIds starIds hFixedIds hStarIds D₁ D₂ D₃ hD₁ hD₂ hD₃ hFree₁ hFree₂ hReserveSub
    (hProtect fixed hFixedProtect) hStarsOutside hLoad hLoad₁ hLoad₂ hReserveLoads (fun _ hi => hi)
    hNoFixed hNoStar (fun i x hx hc => hLater i x hc hx)
  let keep : Ready ≃ {i // later i} :=
    { toFun := fun i => ⟨i.1.1.1,hLater i⟩
      invFun := fun i => by
        let j : {i // i ∉ fixedIds} := ⟨i.1,fun hi => i.2 _ ((hFixedMem _).mp hi).2.1 (Or.inr (Or.inl rfl))⟩
        exact ⟨⟨j,fun hi => i.2 _ ((hStarMem _).mp hi).1 (Or.inl rfl)⟩,
          fun hb => i.2 _ (hb _ (Or.inl rfl)) (Or.inl rfl)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hSum (u : V) (x : C) : (∑ i : Ready, (demand i.1.1.1).directedLoad u x) =
      ∑ i ∈ univ.filter later, (demand i).directedLoad u x := by
    calc
      _ = ∑ i : {i // later i}, (demand i.1).directedLoad u x := keep.sum_comp (fun i => (demand i.1).directedLoad u x)
      _ = _ := (sum_subtype _ (fun _ => by simp) (fun i => (demand i).directedLoad u x)).symm
  refine ⟨_,_,hSub,hD,?_,?_⟩
  · intro u x
    refine (hResidual u x).trans (Eq.trans ?_ (hSum u x))
    exact sum_congr (by ext i; simp only [mem_univ]) (fun _ _ => rfl)
  · intro u x
    refine (hDegree u x).trans (congrArg (_ + ·) (Eq.trans ?_ (hSum u x)))
    exact sum_congr (by ext i; simp only [mem_univ]) (fun _ _ => rfl)

#print axioms placement_complete_post_low_group

end

end DLP.PaperC
