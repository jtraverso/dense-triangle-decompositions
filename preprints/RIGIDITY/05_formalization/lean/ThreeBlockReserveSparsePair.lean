import ThreeBlockPlacementFullTable
import ThreeBlockPlacementColumn

namespace DLP.PaperC

open Finset
open scoped Classical

private theorem reserve_excluded_fiber {R A : Type*}
    (rows : Finset R) (col : R → A) (U T : Finset A) (d Δ t : ℕ)
    (hU : U.card ≤ Δ) (hT : T.card ≤ t)
    (hd : ∀ a, (rows.filter (fun r => col r = a)).card ≤ d) :
    (rows.filter (fun r => col r ∈ U ∪ T)).card ≤ d * (Δ+t) := by
  have h := placement_card_preimage_le rows col (U ∪ T) d (fun a _ => hd a)
  exact h.trans (by
    rw [Nat.mul_comm d]
    exact Nat.mul_le_mul_right d ((card_union_le U T).trans (Nat.add_le_add hU hT)))

/-- The two-column repair uses exactly the sparse-label exclusion
budget. No third column is needed. -/
theorem reserve_sparse_repair {R X Y : Type*}
    (rows : Finset R) (x : R → X) (y : R → Y) (used : Finset (X × Y))
    (p : R) (hp : p ∈ rows) (dx dy hx hy : ℕ)
    (hX : ∀ v, (rows.filter (fun r => x r = v)).card ≤ dx)
    (hY : ∀ v, (rows.filter (fun r => y r = v)).card ≤ dy)
    (hHX : (placementPartners used Prod.snd Prod.fst (x p)).card ≤ hx)
    (hHY : (placementPartners used Prod.fst Prod.snd (y p)).card ≤ hy)
    (hSize : dy*(hx+dx) + dx*(hy+dy) + dx + dy < rows.card)
    (hBad : (x p,y p) ∈ used ∨ ∃ r ∈ rows, r ≠ p ∧ (x r,y r) = (x p,y p)) :
    ∃ x' : R → X, PlacementMatches rows x' x ∧
      (placementCleanPairs rows (fun r => (x r,y r)) used).card <
        (placementCleanPairs rows (fun r => (x' r,y r)) used).card := by
  let X₀ := placementPartners used Prod.fst Prod.snd (y p)
  let X₁ := placementPartners rows x y (y p)
  let Y₀ := placementPartners used Prod.snd Prod.fst (x p)
  let Y₁ := placementPartners rows y x (x p)
  let E₁ := rows.filter (fun r => x r ∈ X₀ ∪ X₁)
  let E₂ := rows.filter (fun r => y r ∈ Y₀ ∪ Y₁)
  let E₃ := rows.filter (fun r => x r = x p)
  let E₄ := rows.filter (fun r => y r = y p)
  have hX₁ : X₁.card ≤ dy := card_image_le.trans (hY _)
  have hY₁ : Y₁.card ≤ dx := card_image_le.trans (hX _)
  have h₁ : E₁.card ≤ dx*(hy+dy) := reserve_excluded_fiber rows x X₀ X₁ dx hy dy hHY hX₁ hX
  have h₂ : E₂.card ≤ dy*(hx+dx) := reserve_excluded_fiber rows y Y₀ Y₁ dy hx dx hHX hY₁ hY
  have h₃ : E₃.card ≤ dx := hX _
  have h₄ : E₄.card ≤ dy := hY _
  let E := E₁ ∪ E₂ ∪ E₃ ∪ E₄
  have hE : E.card < rows.card := by
    have h12 := card_union_le E₁ E₂
    have h123 := card_union_le (E₁ ∪ E₂) E₃
    have h1234 : E.card ≤ (E₁ ∪ E₂ ∪ E₃).card + E₄.card := card_union_le _ _
    omega
  obtain ⟨s,hs,hn⟩ := not_subset.mp (fun h => (not_le_of_gt hE) (card_le_card h))
  have hFree : s ∉ E₁ ∧ s ∉ E₂ ∧ s ∉ E₃ ∧ s ∉ E₄ := by
    simpa only [E,mem_union,not_or,and_assoc] using hn
  have hXL : x s ∉ X₀ ∪ X₁ := fun h => hFree.1 (mem_filter.mpr ⟨hs,h⟩)
  have hYR : y s ∉ Y₀ ∪ Y₁ := fun h => hFree.2.1 (mem_filter.mpr ⟨hs,h⟩)
  have hdiff : x s ≠ x p := fun h => hFree.2.2.1 (mem_filter.mpr ⟨hs,h⟩)
  have hps : p ≠ s := fun h => hdiff (congrArg x h).symm
  let x' (r : R) := x (Equiv.swap p s r)
  have hRow (r : R) (hr : r ∈ rows) : Equiv.swap p s r ∈ rows := by
    by_cases h₀ : r = p
    · simpa [h₀] using hs
    by_cases h₁ : r = s
    · simpa [h₁] using hp
    · rwa [Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  refine ⟨x',?_,?_⟩
  · intro v
    refine card_bij (fun r _ => Equiv.swap p s r) ?_ ?_ ?_
    · intro r hr
      exact mem_filter.mpr ⟨hRow r (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
    · intro r _ w _ h
      exact (Equiv.swap p s).injective h
    · intro r hr
      obtain ⟨hR,hV⟩ := mem_filter.mp hr
      refine ⟨Equiv.swap p s r,mem_filter.mpr ⟨hRow r hR,?_⟩,Equiv.swap_apply_self _ _ _⟩
      simpa [x'] using hV
  · apply (placement_pair_repair rows (fun r => (x r,y r)) (fun r => (x' r,y r)) used hp hs hps
      ?_ ?_ ?_ ?_ ?_ ?_).2 hBad
    · intro r _ h₀ h₁
      simp [x',Equiv.swap_apply_of_ne_of_ne h₀ h₁]
    · intro he
      have he' : (x s,y p) ∈ rows.image (fun r => (x r,y r)) := by simpa [x'] using he
      obtain ⟨r,hr,h⟩ := mem_image.mp he'
      exact hXL (mem_union_right _ (mem_image.mpr
        ⟨r,mem_filter.mpr ⟨hr,congrArg Prod.snd h⟩,congrArg Prod.fst h⟩))
    · intro he
      have he' : (x p,y s) ∈ rows.image (fun r => (x r,y r)) := by simpa [x'] using he
      obtain ⟨r,hr,h⟩ := mem_image.mp he'
      exact hYR (mem_union_right _ (mem_image.mpr
        ⟨r,mem_filter.mpr ⟨hr,congrArg Prod.fst h⟩,congrArg Prod.snd h⟩))
    · intro he
      have he' : (x s,y p) ∈ used := by simpa [x'] using he
      exact hXL (mem_union_left _ (mem_image.mpr ⟨(x s,y p),mem_filter.mpr ⟨he',rfl⟩,rfl⟩))
    · intro he
      have he' : (x p,y s) ∈ used := by simpa [x'] using he
      exact hYR (mem_union_left _ (mem_image.mpr ⟨(x p,y s),mem_filter.mpr ⟨he',rfl⟩,rfl⟩))
    · intro he
      exact hdiff (by simpa [x'] using congrArg Prod.fst he)

/-- Place a sparse label as a simple graph with both prescribed degrees,
using the unrounded obstruction bound of the pair-extension lemma. -/
theorem reserve_place_sparse_pair {X Y : Type*} [Fintype X] [Fintype Y]
    (used : Finset (X × Y)) (dX : X → ℕ) (dY : Y → ℕ) (p dx dy hx hy : ℕ)
    (hSumX : ∑ x : X, dX x = p) (hSumY : ∑ y : Y, dY y = p)
    (hX : ∀ x, dX x ≤ dx) (hY : ∀ y, dY y ≤ dy)
    (hHX : ∀ x, (placementPartners used Prod.snd Prod.fst x).card ≤ hx)
    (hHY : ∀ y, (placementPartners used Prod.fst Prod.snd y).card ≤ hy)
    (hSize : dy*(hx+dx) + dx*(hy+dy) + dx + dy < p) :
    ∃ S : Finset (X × Y), Disjoint S used ∧ S.card = p ∧
      (∀ x, (placementPartners S Prod.snd Prod.fst x).card = dX x) ∧
      (∀ y, (placementPartners S Prod.fst Prod.snd y).card = dY y) := by
  let rows : Finset (Fin p) := univ
  obtain ⟨x₀,hx₀⟩ := placement_column_of_degrees dX p hSumX
  obtain ⟨y,hy₀⟩ := placement_column_of_degrees dY p hSumY
  let states := (univ : Finset (Fin p → X)).filter (fun x => PlacementMatches rows x x₀)
  let score (x : Fin p → X) := (placementCleanPairs rows (fun r => (x r,y r)) used).card
  have hNonempty : states.Nonempty := ⟨x₀,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  obtain ⟨x,hm,hMax⟩ := exists_max_image states score hNonempty
  have hMatch := (mem_filter.mp hm).2
  have hDx (v : X) : (rows.filter (fun r => x r = v)).card = dX v := (hMatch v).trans (hx₀ v)
  have hClean : PlacementPairClean rows (fun r => (x r,y r)) used := by
    intro r hr
    by_contra hn
    have hBad : (x r,y r) ∈ used ∨ ∃ s ∈ rows, s ≠ r ∧ (x s,y s) = (x r,y r) := by
      by_contra ho
      exact hn ⟨fun h => ho (Or.inl h),fun s hs hsr h => ho (Or.inr ⟨s,hs,hsr,h⟩)⟩
    obtain ⟨x',hSame,hBetter⟩ := reserve_sparse_repair rows x y used r hr dx dy hx hy
      (fun v => (hDx v).trans_le (hX v)) (fun v => (hy₀ v).trans_le (hY v)) (hHX _) (hHY _)
      (by simpa [rows] using hSize) hBad
    have hMem : x' ∈ states := mem_filter.mpr ⟨mem_univ _,fun v => (hSame v).trans (hMatch v)⟩
    exact (not_lt_of_ge (hMax x' hMem)) hBetter
  let S := rows.image (fun r => (x r,y r))
  have hInj : Set.InjOn (fun r => (x r,y r)) (rows : Set (Fin p)) := by
    intro r hr s hs he
    by_contra hn
    exact (hClean r hr).2 s hs (fun h => hn h.symm) he.symm
  refine ⟨S,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro e he hu
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    exact (hClean r hr).1 hu
  · simpa [S,rows] using card_image_of_injOn hInj
  · intro v
    have he : placementPartners S Prod.snd Prod.fst v = (rows.filter (fun r => x r = v)).image y := by
      ext w
      constructor
      · intro hw
        obtain ⟨e,he,hey⟩ := mem_image.mp hw
        obtain ⟨he,hex⟩ := mem_filter.mp he
        obtain ⟨r,hr,rfl⟩ := mem_image.mp he
        exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hex⟩,hey⟩
      · intro hw
        obtain ⟨r,hr,hy⟩ := mem_image.mp hw
        obtain ⟨hr,hx⟩ := mem_filter.mp hr
        exact mem_image.mpr ⟨(x r,y r),mem_filter.mpr ⟨mem_image_of_mem _ hr,hx⟩,hy⟩
    rw [he,card_image_of_injOn _]
    · exact hDx v
    · intro r hr s hs hey
      obtain ⟨hr,hx⟩ := mem_filter.mp hr
      obtain ⟨hs,hx'⟩ := mem_filter.mp hs
      exact hInj hr hs (Prod.ext (hx.trans hx'.symm) hey)
  · intro v
    have he : placementPartners S Prod.fst Prod.snd v = (rows.filter (fun r => y r = v)).image x := by
      ext w
      constructor
      · intro hw
        obtain ⟨e,he,hex⟩ := mem_image.mp hw
        obtain ⟨he,hey⟩ := mem_filter.mp he
        obtain ⟨r,hr,rfl⟩ := mem_image.mp he
        exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hey⟩,hex⟩
      · intro hw
        obtain ⟨r,hr,hx⟩ := mem_image.mp hw
        obtain ⟨hr,hy⟩ := mem_filter.mp hr
        exact mem_image.mpr ⟨(x r,y r),mem_filter.mpr ⟨mem_image_of_mem _ hr,hy⟩,hx⟩
    rw [he,card_image_of_injOn _]
    · exact hy₀ v
    · intro r hr s hs hex
      obtain ⟨hr,hy⟩ := mem_filter.mp hr
      obtain ⟨hs,hy'⟩ := mem_filter.mp hs
      exact hInj hr hs (Prod.ext hex (hy.trans hy'.symm))

#print axioms reserve_sparse_repair
#print axioms reserve_place_sparse_pair

end DLP.PaperC
