import ThreeBlockPlacementScaleChart
import ThreeBlockScaleCellOrder

namespace DLP.PaperC

open Finset
open scoped Classical DLP.PaperC

noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [LinearOrder C]

/-- Form the actual groups after selecting a ratio gap. Each group's
loss budget counts the named vertices and every vertex in earlier groups. -/
theorem placement_geometry_of_ratio_cut (cell : V → C) (kept : Finset C)
    (K named : ℕ) (hK : kept.card ≤ K) {β cut ε : ℝ}
    (hβ : 0 < β ∧ β ≤ 1) (hCut : 0 ≤ cut ∧ cut ≤ 1) (hε : 0 < ε)
    (order : List C) (size : ℕ → ℝ)
    (hLen : order.length = kept.card) (hMem : ∀ x, x ∈ order ↔ x ∈ kept)
    (hAt : ∀ j (hj : j < order.length), size j = (Fintype.card (ReserveFibre cell order[j]) : ℝ))
    (hOrder : Monotone size) (hPositive : ∀ j, 0 < size j)
    (hGap : ∀ j < order.length-1, size j/size (j+1) < cut ∨ β ≤ size j/size (j+1))
    (hSizeOrder : ∀ x y, x ∈ kept → y ∈ kept → x < y →
      Fintype.card (ReserveFibre cell x) ≤ Fintype.card (ReserveFibre cell y))
    (hCutBudget : (K : ℝ)*cut ≤ ε/2)
    (hNameBudget : ∀ x ∈ kept, (named : ℝ) ≤ ε*(Fintype.card (ReserveFibre cell x) : ℝ)/2) :
    ∃ r : ℕ, ∃ stage : C → ℕ, ∃ active current : ℕ → Finset C, ∃ E : ℕ → ℕ,
      active 0 = kept ∧ E 0 = named ∧ active r = ∅ ∧ Monotone E ∧
      (∀ x ∈ kept, stage x < r) ∧
      (∀ i x, x ∈ active i ↔ x ∈ kept ∧ i ≤ stage x) ∧
      (∀ i x, x ∈ current i ↔ x ∈ kept ∧ stage x = i) ∧
      (∀ i < r, active (i+1) = active i \ current i ∧ current i ⊆ active i ∧
        E (i+1) = E i + ((univ : Finset V).filter (fun v => cell v ∈ current i)).card) ∧
      ∀ i < r, ∀ hi : (current i).Nonempty,
        ∃ root ∈ current i,
          let m := (Fintype.card (ReserveFibre cell root) : ℝ)
          let n := Fintype.card (PlacementScaleVertex cell (current i))
          (current i).card ≤ K ∧ (E i : ℝ) ≤ ε*m ∧
          (∀ x ∈ active i, m ≤ (Fintype.card (ReserveFibre cell x) : ℝ)) ∧
          (∀ x ∈ current i, (Fintype.card (ReserveFibre cell x) : ℝ) ≤ (1/β^K)*m) ∧
          (∀ x ∈ current i, ∀ y ∈ active i, y ∉ current i → x < y) ∧
          (∀ x ∈ active i, x ∉ current i → (n : ℝ) ≤ ε*(Fintype.card (ReserveFibre cell x) : ℝ)) := by
  let card (x : C) := Fintype.card (ReserveFibre cell x)
  let rank (x : C) := order.idxOf x
  let group (x : C) := scaleGroupIndex size cut (rank x)
  let r := scaleGroupIndex size cut (order.length-1)+1
  let active (i : ℕ) := kept.filter (fun x => i ≤ group x)
  let current (i : ℕ) := kept.filter (fun x => group x = i)
  let past (i : ℕ) := kept.filter (fun x => group x < i)
  let vertices (S : Finset C) := (univ : Finset V).filter (fun v => cell v ∈ S)
  let E (i : ℕ) := named+(vertices (past i)).card
  have hRank (x : C) (hx : x ∈ kept) : rank x < order.length :=
    List.idxOf_lt_length_of_mem ((hMem x).mpr hx)
  have hSize (x : C) (hx : x ∈ kept) : size (rank x) = card x := by
    rw [hAt _ (hRank x hx),List.getElem_idxOf]
  have hEarlier (x y : C) (hx : x ∈ kept) (hy : y ∈ kept) (hxy : group x < group y) :
      (card x : ℝ) < cut*(card y : ℝ) := by
    have hRankOrder : rank x ≤ rank y := by
      by_contra! h
      exact (not_le_of_gt hxy) (scale_group_index_monotone size cut h.le)
    rw [← hSize x hx,← hSize y hy]
    exact scale_groups_separated size cut hCut.1 hOrder hPositive hRankOrder hxy.ne
  have hCells (S : Finset C) : (vertices S).card = ∑ x ∈ S, card x := by
    have hFibre (x : C) : ((univ : Finset V).filter (fun v => cell v = x)).card = card x := by
      simpa only [card,ReserveFibre,mem_univ,true_and] using
        (Fintype.card_subtype (fun v : V => cell v = x)).symm
    rw [← sum_card_fiberwise_eq_card_filter (univ : Finset V) S cell]
    exact sum_congr rfl (by intro x _; simpa only [filter_filter,mem_univ,true_and] using hFibre x)
  have hBound (S : Finset C) (x : C) (hx : x ∈ kept) (hS : S ⊆ kept)
      (hSx : ∀ y ∈ S, group y < group x) :
      ((vertices S).card : ℝ) ≤ ε*(card x : ℝ)/2 := by
    rw [hCells,Nat.cast_sum]
    calc
      _ ≤ ∑ _y ∈ S, cut*(card x : ℝ) :=
        sum_le_sum (fun y hy => (hEarlier y x (hS hy) hx (hSx y hy)).le)
      _ = (S.card : ℝ)*cut*(card x : ℝ) := by simp [mul_assoc]
      _ ≤ (ε/2)*(card x : ℝ) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hS).trans hK)) hCut.1).trans hCutBudget)
        (Nat.cast_nonneg _)
      _ = _ := by ring
  have hStage (x : C) (hx : x ∈ kept) : group x < r := by
    apply Nat.lt_succ_of_le
    exact scale_group_index_monotone size cut (show rank x ≤ order.length-1 from by
      have := hRank x hx
      omega)
  refine ⟨r,group,active,current,E,by simp [active],by simp [E,vertices,past],
    ?_,?_,hStage,(fun _ _ => mem_filter),(fun _ _ => mem_filter),?_,?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,hxr⟩ := mem_filter.mp hx
    exact (not_lt_of_ge hxr) (hStage x hx)
  · intro i j hij
    apply Nat.add_le_add_left
    apply card_le_card
    intro v hv
    have hv' := mem_filter.mp ((mem_filter.mp hv).2)
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hv'.1,hv'.2.trans_le hij⟩⟩
  · intro i _
    refine ⟨?_,?_,?_⟩
    · ext x
      simp only [active,current,mem_sdiff,mem_filter]
      by_cases hx : x ∈ kept
      · simp only [hx,true_and]
        omega
      · simp [hx]
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,he.ge⟩
    · have hJoin : vertices (past (i+1)) = vertices (past i) ∪ vertices (current i) := by
        ext v
        simp only [vertices,past,current,mem_filter,mem_univ,true_and,mem_union]
        by_cases hv : cell v ∈ kept
        · simp only [hv,true_and]
          omega
        · simp [hv]
      have hDisj : Disjoint (vertices (past i)) (vertices (current i)) := by
        apply disjoint_left.mpr
        intro v hv hw
        simp only [vertices,past,current,mem_filter,mem_univ,true_and] at hv hw
        omega
      simp only [E,hJoin,card_union_of_disjoint hDisj,Nat.add_assoc]
      rfl
  · intro i _ hi
    obtain ⟨root,hRoot,hMin⟩ := Finset.exists_min_image (current i) rank hi
    obtain ⟨hRootKept,hRootGroup⟩ := mem_filter.mp hRoot
    refine ⟨root,hRoot,((card_le_card (filter_subset _ _)).trans hK),?_,?_,?_,?_,?_⟩
    · have h := hBound (past i) root hRootKept (filter_subset _ _)
        (fun y hy => ((mem_filter.mp hy).2 : group y < i).trans_le hRootGroup.ge)
      change ((named + (vertices (past i)).card : ℕ) : ℝ) ≤ ε*(card root : ℝ)
      push_cast
      linarith only [h,hNameBudget root hRootKept]
    · intro x hx
      obtain ⟨hx,hix⟩ := mem_filter.mp hx
      have hr : rank root ≤ rank x := by
        rcases eq_or_lt_of_le hix with he | hlt
        · exact hMin x (mem_filter.mpr ⟨hx,he.symm⟩)
        · by_contra! hr
          rw [← hRootGroup] at hlt
          exact (not_le_of_gt hlt) (scale_group_index_monotone size cut hr.le)
      rw [← hSize root hRootKept,← hSize x hx]
      exact hOrder hr
    · intro x hx
      obtain ⟨hx',hGroup⟩ := mem_filter.mp hx
      have hSteps : rank x - rank root ≤ K := by
        have := hRank x hx'
        omega
      have h := scale_group_compare size cut β hβ.1.le (hMin x hx) (fun j _ => hPositive j)
        (fun j hj => hGap j (by have := hRank x hx'; omega)) (hRootGroup.trans hGroup.symm)
      have hProd := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hβ.1.le hβ.2 hSteps)
        (hPositive (rank x)).le).trans h
      rw [hSize root hRootKept,hSize x hx'] at hProd
      have hDiv : (card x : ℝ) ≤ (card root : ℝ)/β^K :=
        (le_div_iff₀ (pow_pos hβ.1 K)).mpr ((mul_comm (card x : ℝ) (β^K)).trans_le hProd)
      simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hDiv
    · intro x hx y hy hny
      obtain ⟨hx',hxg⟩ := mem_filter.mp hx
      obtain ⟨hy',hyg⟩ := mem_filter.mp hy
      have hg : group x < group y := by
        have he : group y ≠ i := fun h => hny (mem_filter.mpr ⟨hy',h⟩)
        omega
      have hStrict := (hEarlier x y hx' hy' hg).trans_le
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hCut.2)
      by_contra! h
      rcases eq_or_lt_of_le h with rfl | hlt
      · exact (lt_irrefl _) hStrict
      · exact (not_le_of_gt hStrict) (Nat.cast_le.mpr (hSizeOrder y x hy' hx' hlt))
    · intro x hx hnx
      obtain ⟨hx,hix⟩ := mem_filter.mp hx
      have hi' : i < group x := lt_of_le_of_ne hix (fun h => hnx (mem_filter.mpr ⟨hx,h.symm⟩))
      rw [placement_scale_order]
      have h := hBound (current i) x hx (filter_subset _ _)
        (fun y hy => ((mem_filter.mp hy).2 : group y = i).trans_lt hi')
      exact h.trans (half_le_self (mul_nonneg hε.le (Nat.cast_nonneg _)))

#print axioms placement_geometry_of_ratio_cut

end

end DLP.PaperC
