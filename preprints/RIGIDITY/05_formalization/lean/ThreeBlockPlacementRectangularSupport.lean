import ThreeBlockReserveSparseLedger

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {X Y L : Type*} [Fintype X] [Fintype Y]

def reserveColorPairs (A : X → Y → Option L) (l : L) : Finset (X × Y) :=
  univ.filter (fun e => A e.1 e.2 = some l)

theorem mem_reserveColorPairs {A : X → Y → Option L} {l : L} {e : X × Y} :
    e ∈ reserveColorPairs A l ↔ A e.1 e.2 = some l := by
  simp [reserveColorPairs]

private theorem reserve_color_pairs_partners (A : X → Y → Option L) (l : L) (r : X) :
    placementPartners (reserveColorPairs A l) Prod.snd Prod.fst r =
      univ.filter (fun c => A r c = some l) := by
  unfold placementPartners reserveColorPairs
  ext c
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨r',c'⟩,⟨h,hR⟩,hC⟩
    change r' = r at hR
    change c' = c at hC
    subst r' c'
    exact h
  · intro h
    exact ⟨(r,c),⟨h,rfl⟩,rfl⟩

private theorem reserve_color_pairs_partners_reverse (A : X → Y → Option L) (l : L) (c : Y) :
    placementPartners (reserveColorPairs A l) Prod.fst Prod.snd c =
      univ.filter (fun r => A r c = some l) := by
  unfold placementPartners reserveColorPairs
  ext r
  simp only [mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨r',c'⟩,⟨h,hC⟩,hR⟩
    change r' = r at hR
    change c' = c at hC
    subst r' c'
    exact h
  · intro h
    exact ⟨(r,c),⟨h,rfl⟩,rfl⟩

private theorem reserve_color_pairs_sum (A : X → Y → Option L) (l : L) :
    (reserveColorPairs A l).card =
      ∑ r : X, (placementPartners (reserveColorPairs A l) Prod.snd Prod.fst r).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset X))
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro r _
  unfold placementPartners
  symm
  apply card_image_of_injOn
  intro a ha b hb hs
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hs

private theorem reserve_color_pairs_row_count (A : X → Y → Option L) (r : X) (l : L) :
    reserveRowCount A r l =
      ((placementPartners (reserveColorPairs A l) Prod.snd Prod.fst r).card : ℤ) := by
  rw [reserve_color_pairs_partners]
  unfold reserveRowCount reserveLabelScore
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro c _
  split_ifs <;> simp

private theorem reserve_color_pairs_col_count (A : X → Y → Option L) (c : Y) (l : L) :
    reserveColumnCount A c l =
      ((placementPartners (reserveColorPairs A l) Prod.fst Prod.snd c).card : ℤ) := by
  rw [reserve_color_pairs_partners_reverse]
  unfold reserveColumnCount reserveLabelScore
  rw [card_filter]
  push_cast
  apply sum_congr rfl
  intro r _
  split_ifs <;> simp

/-- An exact labeling gives disjoint sets of physical pairs. Each
set has both prescribed degree lists and its prescribed mass. -/
theorem reserve_color_pairs_from_counts (A : X → Y → Option L)
    (live : X → Y → Prop) (left : X → L → ℕ) (right : Y → L → ℕ) (mass : L → ℕ)
    (hLive : ∀ r c, (A r c).isSome ↔ live r c)
    (hLeft : ∀ r l, reserveRowCount A r l = left r l)
    (hRight : ∀ c l, reserveColumnCount A c l = right c l)
    (hMass : ∀ l, ∑ r, left r l = mass l) :
    Pairwise (fun l l' => Disjoint (reserveColorPairs A l) (reserveColorPairs A l')) ∧
    (∀ r c, live r c ↔ ∃ l, (r,c) ∈ reserveColorPairs A l) ∧
    ∀ l, (reserveColorPairs A l).card = mass l ∧
      (∀ r, (placementPartners (reserveColorPairs A l) Prod.snd Prod.fst r).card = left r l) ∧
      (∀ c, (placementPartners (reserveColorPairs A l) Prod.fst Prod.snd c).card = right c l) := by
  refine ⟨?_,?_,?_⟩
  · intro l l' hne
    apply disjoint_left.mpr
    intro e he he'
    exact hne (Option.some.inj ((mem_reserveColorPairs.mp he).symm.trans (mem_reserveColorPairs.mp he')))
  · intro r c
    constructor
    · intro h
      obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp ((hLive r c).mpr h)
      exact ⟨l,mem_reserveColorPairs.mpr hl⟩
    · rintro ⟨l,hl⟩
      apply (hLive r c).mp
      have he : A r c = some l := mem_reserveColorPairs.mp hl
      simp [he]
  · intro l
    have hx (r : X) :
        (placementPartners (reserveColorPairs A l) Prod.snd Prod.fst r).card = left r l := by
      exact_mod_cast ((reserve_color_pairs_row_count A r l).symm.trans (hLeft r l))
    have hy (c : Y) :
        (placementPartners (reserveColorPairs A l) Prod.fst Prod.snd c).card = right c l := by
      exact_mod_cast ((reserve_color_pairs_col_count A c l).symm.trans (hRight c l))
    exact ⟨by rw [reserve_color_pairs_sum]; simpa only [hx] using hMass l,hx,hy⟩

theorem reserve_color_pairs_realize (D : ReservePairLedger X Y L)
    (A : X → Y → Option D.labels)
    (hLive : ∀ r c, (A r c).isSome ↔ D.live r c)
    (hLeft : ∀ r l, reserveRowCount A r l = D.left r l)
    (hRight : ∀ c l, reserveColumnCount A c l = D.right c l) :
    Pairwise (fun l l' => Disjoint (reserveColorPairs A l) (reserveColorPairs A l')) ∧
    (∀ r c, D.live r c ↔ ∃ l, (r,c) ∈ reserveColorPairs A l) ∧
    ∀ l, (reserveColorPairs A l).card = D.mass l ∧
      (∀ r, (placementPartners (reserveColorPairs A l) Prod.snd Prod.fst r).card = D.left r l) ∧
      (∀ c, (placementPartners (reserveColorPairs A l) Prod.fst Prod.snd c).card = D.right c l) :=
  reserve_color_pairs_from_counts A D.live D.left D.right D.mass hLive hLeft hRight D.leftMass

#print axioms reserve_color_pairs_from_counts
#print axioms reserve_color_pairs_realize

end

end DLP.PaperC
