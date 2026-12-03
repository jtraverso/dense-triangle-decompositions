import ThreeBlockPlacementScaleSchedule
import ThreeBlockPlacementScaleGeometry
import ThreeBlockPlacementScaleFold
import ThreeBlockPlacementInitialRecords

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

variable {C : Type} [Fintype C] [LinearOrder C]

/-- Sufficiency with a specified count gap, width, and cell order threshold. -/
def PlacementRecordsAt (K q W H b b' L : ℕ) : Prop :=
      ∀ {V I : Type} [Fintype V] {cell : V → C},
        ∀ (G : Host V I) (F : Set (Multiset I)) (kept named : Finset C)
          (types : List (PlacementDemand cell)) (tiny : List (Finset (Finset V))),
          let size (x : C) := Fintype.card (ReserveFibre cell x)
          kept.Nonempty → kept.card ≤ K → named.card ≤ H → Disjoint kept named →
          (∀ x ∈ kept, L ≤ size x) →
          (∀ x y, x ∈ kept → y ∈ kept → x < y → size x ≤ size y) →
          (∀ x ∈ named, ∃ u, cell u = x ∧ ∀ v, cell v = x → v = u) →
          types.Pairwise (fun P Q => P.count ≤ Q.count) → types.length ≤ q →
          (∀ P ∈ types, P.Allows G F) →
          (∀ P ∈ types, ∀ x, P.Contains x → x ∈ kept ∨ x ∈ named) →
          (∀ P ∈ types, P.count < b ∨ b' ≤ P.count) →
          List.Forall₂ (fun P D => P.Realizes G F D)
            (types.filter (fun P => decide (P.count < b))) tiny →
          tiny.Pairwise (fun D T => Disjoint (D.biUnion triEdges) (T.biUnion triEdges)) →
          (∀ P ∈ types, ∀ u, P.Contains (cell u) →
            |(P.degree u : ℝ)-P.count/size (cell u)| ≤ W) →
          (∀ u x, placementDirectedDegree cell (edges G) u x = placementLoadSum types u x) →
          ∃ D : Finset (Finset V), IsDecomposition G F (edges G) D ∧
            tiny.foldr (fun T S => T ∪ S) ∅ ⊆ D

set_option maxHeartbeats 2500000 in
/-- A sorted list of physical degree records and a certified tiny
diagram suffice once the kept cells exceed the preselected threshold. -/
theorem placement_sufficiency_of_records (K q W H A b b' : ℕ) (hK : 0 < K) (hq : 0 < q)
    (hA : 0 < A) (hInitial : placement_initial_count_bound q H A W b < b')
    {b₀ δ εLow mLow : ℝ} (hb₀ : 0 < b₀) (hCount : b₀ ≤ (b' : ℝ)) (hδ : 0 < δ) (hεLow : 0 < εLow)
    (hBudget : ∀ m ε : ℝ, mLow ≤ m → ε ≤ εLow →
      let F₀ := 2*(q*b)+q*(A+W)
      1/m+W/b₀+2*(2*(ε+F₀/m)+2*(W/(A : ℝ)+W*F₀/b₀)+(4*(q : ℝ)+2)*(δ+2*(W/m)+W^2/b₀)) < 1) :
    ∃ L : ℕ, 2 ≤ L ∧ PlacementRecordsAt (C := C) K q W H b b' L := by
  let F₀ := 2*(q*b)+q*(A+W)
  obtain ⟨ratio,L,hL,_,hRatio,hRange,hAdmit⟩ :=
    placement_choose_realization_scale_schedule (C := C) K q W F₀ H hK hq
      (show 0 < (A : ℝ) from Nat.cast_pos.mpr hA) hb₀ hδ hεLow hBudget
  refine ⟨L,hL,?_⟩
  unfold PlacementRecordsAt
  intro V I _ cell G F kept named types tiny size hKept hKeptCard hNamedCard hDisj hMinimum hOrder hSingleton
    hSort hLen hAllows hSupport hCounts hTiny hSep hWidth hLedger
  obtain ⟨order,m,_,hLenOrder,hMem,hSizes,hMonotone,hPositive,_,k,hk,hGap⟩ :=
    scale_choose_ratio_cut_on_cells kept size hKept
      (fun x hx => (show 0 < L by omega).trans_le (hMinimum x hx)) K hKeptCard ratio hRatio
  obtain ⟨ε,hε,hεHalf,hCut,hNamed,hScale⟩ := hAdmit k hk
  obtain ⟨r,stage,act,cur,E,hStart,hE₀,hEmpty,hE,hStage,hAct,hCur,hTransition,hGeo⟩ :=
    placement_geometry_of_ratio_cut cell kept K named.card hKeptCard (hRange k)
      ⟨(hRange (k+1)).1.le,(hRange (k+1)).2⟩ hε order m hLenOrder hMem hSizes hMonotone hPositive hGap
      hOrder hCut (fun x hx => (Nat.cast_le.mpr hNamedCard).trans (hNamed (size x) (hMinimum x hx)))
  let firstStage (P : PlacementDemand cell) := min (stage P.x) (min (stage P.y) (stage P.z))
  let earlier (P : PlacementDemand cell) := E (firstStage P)
  have hInKept (P : PlacementDemand cell) (hp : P ∈ types) (hn : ¬ P.touchesNamed named)
      (x : C) (hx : P.Contains x) : x ∈ kept := by
    apply (hSupport P hp x hx).resolve_right
    intro hxN
    apply hn
    rcases hx with rfl | rfl | rfl
    · exact Or.inl hxN
    · exact Or.inr (Or.inl hxN)
    · exact Or.inr (Or.inr hxN)
  have hFirst (P : PlacementDemand cell) (x : C) (hx : P.Contains x) : firstStage P ≤ stage x := by
    rcases hx with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hFirstRoot (P : PlacementDemand cell) : ∃ x, P.Contains x ∧ stage x = firstStage P := by
    rcases min_cases (stage P.x) (min (stage P.y) (stage P.z)) with h | h
    · exact ⟨P.x,Or.inl rfl,h.1.symm⟩
    · rcases min_cases (stage P.y) (stage P.z) with h' | h'
      · exact ⟨P.y,Or.inr (Or.inl rfl),(h.1.trans h'.1).symm⟩
      · exact ⟨P.z,Or.inr (Or.inr rfl),(h.1.trans h'.1).symm⟩
  have hPreSize (P : PlacementDemand cell) (hp : P ∈ types) (_ : b ≤ P.count)
      (hn : ¬ P.touchesNamed named) (x : C) (hx : P.Contains x) : (earlier P : ℝ)+1 ≤ size x := by
    obtain ⟨c,hc,hFirstC⟩ := hFirstRoot P
    have hck := hInKept P hp hn c hc
    have hxk := hInKept P hp hn x hx
    have hj : firstStage P < r := hFirstC ▸ hStage c hck
    have hcr := (hCur _ _).mpr ⟨hck,hFirstC⟩
    have hxa := (hAct _ _).mpr ⟨hxk,hFirst P x hx⟩
    obtain ⟨y,hy,_,hBefore,hMin,_,_,_⟩ := hGeo _ hj ⟨c,hcr⟩
    have hyk := ((hCur _ _).mp hy).1
    have h2 : (2 : ℝ) ≤ size y := by exact_mod_cast hL.trans (hMinimum y hyk)
    have hεm := mul_le_mul_of_nonneg_right hεHalf (Nat.cast_nonneg (size y) : (0 : ℝ) ≤ size y)
    have hLe := hMin x hxa
    change (E (firstStage P) : ℝ)+1 ≤ size x
    linarith only [hBefore,hεm,h2,hLe]
  have hGapInit : placement_initial_count_bound q named.card A W b < b' := by
    unfold placement_initial_count_bound at hInitial ⊢
    exact (max_le_max le_rfl (max_le_max le_rfl (Nat.mul_le_mul_left _ (Nat.add_le_add_left hNamedCard _)))).trans_lt hInitial
  obtain ⟨D₀,remaining,hD₀,hTinyD,hSub,hKeep,hLoad,_,hUsed⟩ :=
    placement_initial_from_records G F named (fun x => (size x : ℝ)) earlier types tiny q b b' A W
      hGapInit hSort hLen hAllows hCounts hTiny hSep hPreSize
      (fun P hp _ _ u hu => by have hh := (abs_le.mp (hWidth P hp u hu)).2; linarith only [hh])
      hSingleton hLedger
  have hRemain (P : PlacementDemand cell) (hp : P ∈ remaining) : ∀ x, P.Contains x → x ∈ kept :=
    hInKept P (hSub.subset hp) ((hKeep P).mp hp).2.2.1
  have hStartRecords : placementActiveRecords (act 0) remaining = remaining := by
    rw [hStart,placementActiveRecords]
    apply List.filter_eq_self.mpr
    intro P hp
    simpa using hRemain P hp
  have hUsed₀ (u : V) (x : C) (hu : cell u ∈ act 0) (hx : x ∈ act 0) :
      placementDirectedDegree cell (D₀.biUnion triEdges) u x ≤ E 0+F₀ := by
    rw [hStart] at hu hx
    rw [hE₀]
    simpa only [F₀,Nat.add_comm] using hUsed u x
      (fun h => disjoint_left.mp hDisj hu h) (fun h => disjoint_left.mp hDisj hx h)
  have hDone := placement_fold_scales G F remaining r F₀ act cur E hEmpty
    (fun i hi => by
      rw [(hTransition i hi).1]
      ext x
      simp only [mem_sdiff])
    (fun i hi => by
      refine (congrArg (E i + ·) (congrArg Finset.card ?_)).le.trans (hTransition i hi).2.2.ge
      ext v
      simp only [mem_filter])
    ?_ (D₀.biUnion triEdges) D₀ hD₀ hUsed₀ (fun u x => by rw [hStartRecords]; exact hLoad u x)
  · obtain ⟨D,hD,hD₀D⟩ := hDone
    exact ⟨D,hD,hTinyD.trans hD₀D⟩
  intro i hi used hCap hActual
  by_cases hi' : (cur i).Nonempty
  · obtain ⟨root,hRoot,hCard,hEarly,hMin,hMax,hFirstOrder,hSeparation⟩ := hGeo i hi hi'
    let rs := placementActiveRecords (act i) remaining
    have hRs : rs.Sublist types := (List.filter_sublist : rs.Sublist remaining).trans hSub
    have hWhere (P : PlacementDemand cell) (hp : P ∈ rs) : ∀ x, P.Contains x → x ∈ act i := by
      have hp' := (List.mem_filter.mp hp).2
      simpa only [decide_eq_true_eq] using hp'
    have hLarge (P : PlacementDemand cell) (hp : P ∈ rs) :
        (A : ℝ)*(E i+1) ≤ (P.count : ℝ) ∧ b₀ ≤ (P.count : ℝ) := by
      have hpr : P ∈ remaining := (List.mem_filter.mp hp).1
      have hP := (hKeep P).mp hpr
      have hStage' : i ≤ firstStage P := by
        apply le_min ((hAct _ _).mp (hWhere P hp P.x (Or.inl rfl))).2
        exact le_min ((hAct _ _).mp (hWhere P hp P.y (Or.inr (Or.inl rfl)))).2
          ((hAct _ _).mp (hWhere P hp P.z (Or.inr (Or.inr rfl)))).2
      have hLarge' : A*(E i+1) ≤ P.count :=
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hE hStage') _)).trans hP.2.2.2
      refine ⟨?_,hCount.trans (Nat.cast_le.mpr ((hCounts P hP.1).resolve_left (not_lt_of_ge hP.2.1)))⟩
      exact_mod_cast hLarge'
    have hThreshold : (L : ℝ) ≤ size root := Nat.cast_le.mpr (hMinimum root ((hCur _ _).mp hRoot).1)
    have hh : PlacementScaleAt q W F₀ (cur i) (K : ℝ) (1/(ratio k)^K) (A : ℝ) b₀ ε (L : ℝ) := @hScale (cur i)
    unfold PlacementScaleAt at hh
    obtain ⟨U,Q,hU,hQ,hNext,_,hLoss⟩ := hh G F used (act i) rs (E i) ε (size root)
      hi' (Nat.cast_le.mpr hCard) (hTransition i hi).2.1 hε.le le_rfl hThreshold hEarly hMin hMax
      (fun x y hx hy hxy => Nat.cast_le.mpr (hOrder x y ((hAct _ _).mp hx).1 ((hAct _ _).mp hy).1 hxy))
      hFirstOrder hSeparation hCap (hSort.sublist hRs) (hRs.length_le.trans hLen)
      (fun P hp => hAllows P (hRs.subset hp)) hWhere hLarge
      (fun P hp => hWidth P (hRs.subset hp)) hActual
    refine ⟨U,Q,hU,hQ,hNext,fun u x hu hx => ?_⟩
    refine (hLoss u x (by simpa only [mem_sdiff] using hu) (by simpa only [mem_sdiff] using hx)).trans_eq
      (congrArg (E i+F₀+·) ?_)
    refine (placement_scale_order (cell := cell) (cur i)).trans (congrArg Finset.card ?_)
    ext v
    simp only [mem_filter]
  · have he := not_nonempty_iff_eq_empty.mp hi'
    refine ⟨∅,∅,empty_subset _,by simp [IsDecomposition],?_,?_⟩
    · simpa [he,placementLaterRecords] using hActual
    · simpa [he] using hCap

#print axioms placement_sufficiency_of_records

end

end DLP.PaperC
