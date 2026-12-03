import ThreeBlockPlacementInternalDensitySchedule
import ThreeBlockPlacementCurrentScaleGeometry
import ThreeBlockPlacementLowGroupRecords
import ThreeBlockPlacementOrientPostLow
import ThreeBlockPlacementNamedBudget

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

variable {C : Type} [Fintype C] [LinearOrder C]

/-- Placement for one scale at a specified tolerance and minimum order. -/
def PlacementScaleAt (q W F₀ : ℕ) (current : Finset C)
    (K Λ A b₀ ε₀ m₀ : ℝ) : Prop :=
        ∀ {V I : Type} [Fintype V] {cell : V → C},
        ∀ (H : Host V I) (F : Set (Multiset I)) (used : Finset (Sym2 V))
          (active : Finset C) (types : List (PlacementDemand cell)) (E : ℕ) (ε m : ℝ),
          let n := Fintype.card (PlacementScaleVertex cell current)
          let size (x : C) := (Fintype.card (ReserveFibre cell x) : ℝ)
          let available := edges H \ used
          let next := placementLaterRecords current types
          current.Nonempty → (current.card : ℝ) ≤ K → current ⊆ active →
          0 ≤ ε → ε ≤ ε₀ → m₀ ≤ m → (E : ℝ) ≤ ε*m →
          (∀ x ∈ active, m ≤ size x) → (∀ x ∈ current, size x ≤ Λ*m) →
          (∀ x y, x ∈ active → y ∈ active → x < y → size x ≤ size y) →
          (∀ x ∈ current, ∀ y ∈ active, y ∉ current → x < y) →
          (∀ x ∈ active, x ∉ current → (n : ℝ) ≤ ε*size x) →
          (∀ u x, cell u ∈ active → x ∈ active → placementDirectedDegree cell used u x ≤ E+F₀) →
          types.Pairwise (fun P Q => P.count ≤ Q.count) → types.length ≤ q →
          (∀ P ∈ types, P.Allows H F) →
          (∀ P ∈ types, ∀ x, P.Contains x → x ∈ active) →
          (∀ P ∈ types, A*(E+1) ≤ (P.count : ℝ) ∧ b₀ ≤ (P.count : ℝ)) →
          (∀ P ∈ types, ∀ u, P.Contains (cell u) → |(P.degree u : ℝ)-P.count/size (cell u)| ≤ W) →
          (∀ u x, placementDirectedDegree cell available u x = placementLoadSum types u x) →
          ∃ (spent : Finset (Sym2 V)) (D : Finset (Finset V)), spent ⊆ available ∧
            IsDecomposition H F spent D ∧
            (∀ u x, placementDirectedDegree cell (edges H \ (used ∪ spent)) u x = placementLoadSum next u x) ∧
            (∀ u x, placementDirectedDegree cell available u x =
              placementDirectedDegree cell spent u x + placementLoadSum next u x) ∧
            ∀ u x, cell u ∈ active \ current → x ∈ active \ current →
              placementDirectedDegree cell (used ∪ spent) u x ≤ E+F₀+n

set_option maxHeartbeats 3800000 in
/-- Realize one whole scale from its original sorted records. The next
ledger is exactly the original list restricted to the later cells. -/
theorem placement_realize_scale (q W F₀ : ℕ) (hq : 0 < q) {K Λ A b₀ δ εLow mLow : ℝ}
    (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) (hA : 0 < A) (hb₀ : 0 < b₀) (hδ : 0 < δ) (hεLow : 0 < εLow)
    (hBudget : ∀ m ε : ℝ, mLow ≤ m → ε ≤ εLow →
      1/m+W/b₀+2*(2*(ε+F₀/m)+2*(W/A+W*F₀/b₀)+(4*(q : ℝ)+2)*(δ+2*(W/m)+W^2/b₀)) < 1) :
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B → ∀ current : Finset C,
      ∃ ε₀ > 0, ∃ m₀ > 0, PlacementScaleAt q W F₀ current K Λ A b₀ ε₀ m₀ := by
  obtain ⟨B₀,hB₀,hSchedule⟩ := placement_choose_internal_density_schedule (C := C) q W F₀ hq hK hΛ hδ
  refine ⟨B₀,hB₀,?_⟩
  intro B hB current
  obtain ⟨a,_,ha,haPos,εPost,hεPost,mPost,hmPost,N,hPost⟩ := hSchedule B hB current
  have hB' : (0 : ℝ) < B := Nat.cast_pos.mpr (hB₀.trans hB)
  let εB := δ/(2*(B : ℝ))
  let mB := 2*(B : ℝ)*(F₀+W+1)/δ
  let ε₀ := min εPost (min εLow εB)
  let m₀ := max mPost (max mLow (max mB (N : ℝ)))
  refine ⟨ε₀,lt_min hεPost (lt_min hεLow (by dsimp only [εB]; positivity)),
    m₀,hmPost.trans_le (le_max_left _ _),?_⟩
  unfold PlacementScaleAt
  intro V I _ cell H F used active types E ε m n size available next hNonempty hCard hCurrent
    hε hε₀ hm hEarly hCell hMax hOrder hFirst hSep hUsed hSort hLen hAllow hActive hLarge hWidth hLoad
  have hm' := hmPost.trans_le ((le_max_left _ _).trans hm)
  have hεLow' := hε₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmLow' := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hN : N ≤ n := by
    obtain ⟨x,hx⟩ := hNonempty
    have hFibre : (N : ℝ) ≤ size x :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))).trans
        (hCell _ (hCurrent hx))
    change (N : ℝ) ≤ (Fintype.card (ReserveFibre cell x) : ℝ) at hFibre
    have hN' : N ≤ Fintype.card (ReserveFibre cell x) := by exact_mod_cast hFibre
    exact hN'.trans (placement_scale_fibre_card_le (cell := cell) current ⟨x,hx⟩)
  let R := (B : ℝ)*(E+F₀+W+1)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hRSmall : R/m ≤ δ := by
    have he := (le_div_iff₀ (show 0 < 2*(B : ℝ) by positivity)).mp
      (hε₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hmb : mB ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
    have hterm := (div_le_iff₀ hδ).mp hmb
    apply (div_le_iff₀ hm').mpr
    dsimp only [R,mB] at hterm ⊢
    nlinarith only [hterm,mul_le_mul_of_nonneg_right he hm'.le,mul_le_mul_of_nonneg_left hEarly hB'.le]
  let initial (i : Fin types.length) := types.get i
  obtain ⟨k,hk,hGap⟩ := placement_pick_internal_cut current initial q (by simpa using hLen) hm' a ha
  let τ := a (k+1)
  let θ := a k
  have hDensity : max τ (R/m) ≤ δ := max_le ((hPost k hk).1) hRSmall
  have hCut (P : PlacementDemand cell) (hp : P ∈ types) (hi : ∀ x, P.Contains x → x ∈ current) :
      (P.count : ℝ) ≤ τ*m^2 ∨ θ*m^2 ≤ (P.count : ℝ) := by
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hp
    simpa only [initial,List.get_eq_getElem,he,τ,θ] using hGap ⟨j,hj⟩
      (by simpa only [initial,List.get_eq_getElem,he] using hi)
  obtain ⟨D₁,remaining,hRemain,hClass,hD₁,hFree,hInside,hRecords,hInternal,hCross,hOutside,hLaterEq⟩ :=
    placement_low_group_from_records H F active current size types used E F₀ q hUsed hSort hLen hAllow hActive
      hCell hm' (Nat.cast_nonneg W) hA hb₀ hR (haPos (k+1)).le hε
      (fun x hx => Nat.cast_le.mpr (placement_scale_fibre_card_le (cell := cell) current ⟨x,hx⟩))
      hSep hEarly hLarge (fun P hp u hu => by have h := (abs_le.mp (hWidth P hp u hu)).2; linarith only [h])
      hCut hDensity (hBudget m ε hmLow' hεLow') hLoad
  let raw (i : Fin remaining.length) := remaining.get i
  have hRaw (i : Fin remaining.length) : raw i ∈ remaining := List.get_mem _ _
  obtain ⟨demand,hOrient⟩ := placement_orient_post_low_records H F current raw size m R θ
    (fun i => hAllow _ (hRemain.subset (hRaw i))) (fun i => hClass _ (hRaw i))
  let bulk (i : Fin remaining.length) := ∀ x, (demand i).Contains x → x ∈ current
  let later (i : Fin remaining.length) := ∀ x ∈ current, ¬ (demand i).Contains x
  have hShape (i : Fin remaining.length) := (hOrient i).2.2.2.2.2
  have hBulkMass (i : Fin remaining.length) (hi : bulk i) : θ*m^2 ≤ ((demand i).count : ℝ) := by
    rcases hShape i with hb | ⟨hf, _⟩ | hl
    · exact hb.2
    · rcases hf with ⟨hf,_⟩ | hs
      · exact (hf.1 (hi _ (Or.inl rfl))).elim
      · exact (hs.2.1 (hi _ (Or.inr (Or.inl rfl)))).elim
    · exact (hl _ (hi _ (Or.inl rfl)) (Or.inl rfl)).elim
  obtain ⟨hn,_,hFraction,hMass,hDense⟩ := placement_current_scale_geometry current hNonempty demand bulk
    (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hΛ) hm' (haPos k).le hCard
    (fun x hx => ⟨hCell _ (hCurrent hx),hMax x hx⟩) (fun _ hi => hi) hBulkMass
  obtain ⟨T,hT,hFaces⟩ := placement_compact_template_mem current demand bulk (fun _ hi => hi)
  let first := D₁.biUnion triEdges
  let used' := used ∪ first
  have hJ : remaining.length ≤ q := hRemain.length_le.trans hLen
  have hLoad' (u : V) (x : C) : placementDirectedDegree cell (edges H \ used') u x =
      ∑ i, (demand i).directedLoad u x := by
    rw [hRecords,← placement_indexed_list_load]
    exact sum_congr rfl (fun i _ => ((hOrient i).2.2.2.2.1 u x).symm)
  obtain ⟨_,hUpper⟩ := hPost k hk
  have hRealize : PlacementPostLowGroupAt (J := Fin remaining.length) q W F₀ B current (T : Set _)
      (1/(K*Λ)) (min 1 (θ/Λ^2)) (θ/(K*Λ)^2) εPost τ mPost N :=
    @hUpper remaining.length hJ T hT
  unfold PlacementPostLowGroupAt at hRealize
  obtain ⟨second,D₂,hSecond,hD₂,hNext,hBalance₂⟩ := hRealize (by simpa using hJ) H F used' active demand E ε τ m
    hn hN hε (hε₀.trans (min_le_left _ _)) (haPos (k+1)).le le_rfl ((le_max_left _ _).trans hm) hEarly
    hCurrent hCell hOrder hFirst hFraction hSep
    (fun i x hx => hActive _ (hRemain.subset (hRaw i)) x (((hOrient i).2.2.1 x).mp hx))
    (fun i => (hOrient i).1)
    (fun i => (hShape i).elim (fun h => Or.inl h.1) (fun h => h.elim
      (fun hf => hf.1.elim (fun h => Or.inr (Or.inl h.1)) (fun h => Or.inr (Or.inr (Or.inl h))))
      (fun hl => Or.inr (Or.inr (Or.inr hl)))))
    (by
      intro i hi
      rcases hShape i with hb | ⟨hf,_⟩ | hl
      · exact (hi.1 (hb.1 _ (Or.inl rfl))).elim
      · exact hf.elim And.right (fun hs => (hi.1 hs.1).elim)
      · exact (hl _ hi.2.1 (Or.inr (Or.inl rfl))).elim)
    (fun i hb hl => ((hShape i).resolve_left (fun h => hb h.1)).resolve_right hl |>.2)
    (by
      intro i u hi
      rw [(hOrient i).2.1,(hOrient i).2.2.2.1 u]
      exact hWidth _ (hRemain.subset (hRaw i)) u (((hOrient i).2.2.1 _).mp hi))
    hLoad' (fun u x hu hx => hInternal u x (hCurrent hu) (hCurrent hx))
    (by
      intro u x hu hx hux
      have hc := hCross u x hu hx (hux.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1))
      change (placementDirectedDegree cell used' u x : ℝ) ≤ E+F₀+q*(R+W) at hc
      apply (Nat.cast_le (α := ℝ)).mp
      push_cast
      exact hc)
    hOutside hFaces.symm hMass hDense
  have hNextSum (u : V) (x : C) : (∑ i ∈ univ.filter later, (demand i).directedLoad u x) =
      placementLoadSum next u x := by
    change _ = placementLoadSum (placementLaterRecords current types) u x
    rw [← hLaterEq]
    calc
      _ = ∑ i ∈ (univ : Finset (Fin remaining.length)).filter
          (fun i => ∀ y ∈ current, ¬ (raw i).Contains y), (raw i).directedLoad u x := by
        refine sum_congr ?_ (fun i _ => (hOrient i).2.2.2.2.1 u x)
        ext i
        simp only [mem_filter,mem_univ,true_and,later,(hOrient i).2.2.1]
      _ = _ := by
        let p (P : PlacementDemand cell) := decide (∀ y ∈ current, ¬ P.Contains y)
        have hIndex : (univ : Finset (Fin remaining.length)).filter (fun i =>
            ∀ y ∈ current, ¬ (raw i).Contains y) = univ.filter (fun i => p (remaining.get i)) := by
          ext i
          simp [raw,p]
        rw [hIndex]
        change (∑ i ∈ univ.filter (fun i => p (remaining.get i)), (remaining.get i).directedLoad u x) = _
        rw [placement_filtered_indexed_list_load remaining p,placementLaterRecords]
        congr 1
        apply List.filter_congr
        intro P _
        by_cases h : ∀ y ∈ current, ¬ P.Contains y <;> simp [p,h] <;> assumption
  have hFirstSub : first ⊆ available := by
    intro e he
    obtain ⟨P,hP,hE⟩ := mem_biUnion.mp he
    exact mem_sdiff.mpr ⟨triEdges_subset_edges (hD₁.1 P hP) hE,disjoint_left.mp hFree he⟩
  have hAvail : edges H \ used' = available \ first := by
    ext e
    simp only [available,used',mem_sdiff,mem_union,not_or,and_assoc]
  have hSecondSub : second ⊆ available \ first := hAvail ▸ hSecond
  have hApart : Disjoint first second := disjoint_left.mpr (fun e h₁ h₂ => (mem_sdiff.mp (hSecondSub h₂)).2 h₁)
  let spent := first ∪ second
  have hRes : edges H \ (used ∪ spent) = (edges H \ used') \ second := by
    ext e
    simp only [used',spent,mem_sdiff,mem_union,not_or,and_assoc]
  have hSplit (u : V) (x : C) : placementDirectedDegree cell available u x =
      placementDirectedDegree cell spent u x + placementLoadSum next u x := by
    have h := placement_directed_degree_union (cell := cell)
      (show Disjoint first (available \ first) from disjoint_left.mpr (fun e h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)) u x
    rw [union_comm first _,sdiff_union_of_subset hFirstSub,← hAvail,hBalance₂,hNextSum] at h
    rw [placement_directed_degree_union hApart,add_assoc]
    exact h
  refine ⟨spent,D₁ ∪ D₂,union_subset hFirstSub (hSecondSub.trans sdiff_subset),hD₁.union hD₂ hApart,
    (fun u x => by rw [hRes]; exact (hNext u x).trans (hNextSum u x)),hSplit,?_⟩
  intro u x hu hx
  let test (P : PlacementDemand cell) := decide (∃ y ∈ current, P.Contains y)
  let meeting := types.filter test
  have hKeep : types.filter (fun P => !test P) = next := by
    change _ = placementLaterRecords current types
    unfold placementLaterRecords
    apply List.filter_congr
    intro P _
    by_cases h : ∃ y ∈ current, P.Contains y
    · have hn : ¬ ∀ y ∈ current, ¬ P.Contains y := by
        obtain ⟨y,hy,hP⟩ := h
        exact fun h' => h' y hy hP
      simp [test,h,hn]
    · have hp : ∀ y ∈ current, ¬ P.Contains y := fun y hy hP => h ⟨y,hy,hP⟩
      simpa [test,h] using hp
  have hMeeting (P : PlacementDemand cell) (hp : P ∈ meeting) : ∃ y ∈ current, P.Contains y :=
    of_decide_eq_true (List.mem_filter.mp hp).2
  have hSpentLoad : placementDirectedDegree cell spent u x = placementLoadSum meeting u x := by
    apply Nat.add_right_cancel (show
      placementDirectedDegree cell spent u x + placementLoadSum next u x =
        placementLoadSum meeting u x + placementLoadSum next u x from ?_)
    rw [← hSplit u x,hLoad,← hKeep]
    exact (placement_load_sum_split types test u x).symm
  have hBound := placement_group_later_load_budget current meeting types available List.filter_sublist
    hMeeting (fun a b => (hLoad a b).ge) u x (mem_sdiff.mp hu).2
  have hBound' : placementLoadSum meeting u x ≤ n := by
    change placementLoadSum meeting u x ≤ Fintype.card (PlacementScaleVertex cell current)
    rw [placement_scale_order (cell := cell) current]
    convert hBound using 1
    congr 1
    ext v
    simp only [mem_filter]
  have hDisj : Disjoint used spent := disjoint_left.mpr (fun e h₁ h₂ =>
    (mem_sdiff.mp (union_subset hFirstSub (hSecondSub.trans sdiff_subset) h₂)).2 h₁)
  rw [placement_directed_degree_union hDisj,hSpentLoad]
  exact Nat.add_le_add (hUsed u x (mem_sdiff.mp hu).1 (mem_sdiff.mp hx).1) hBound'

#print axioms placement_realize_scale

end

end DLP.PaperC
