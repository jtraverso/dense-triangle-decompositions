import ThreeBlockReserveSchedule

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- Every draw in a positive-mass trajectory belongs to the pool selected
by its preceding history. Histories are stored in reverse order. -/
theorem reserve_path_mem_pool_at (pool : List V → Finset V) (fallback : V)
    (history path : List V) (k : ℕ) (hk : k < path.length)
    (hMass : reserve_joint_weight (reserve_uniform_draw pool) history path ≠ 0) :
    path[k]?.getD fallback ∈ pool ((path.take k).reverse ++ history) := by
  induction path generalizing k history with
  | nil => simp at hk
  | cons a tail ih =>
    rw [reserve_joint_weight, mul_ne_zero_iff] at hMass
    cases k with
    | zero =>
      by_contra h
      have ha : a ∉ pool history := by simpa using h
      exact hMass.1 (by simp [reserve_uniform_draw, ha])
    | succ k =>
      have hk' : k < tail.length := by simpa using hk
      simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using
        ih (a :: history) k hk' hMass.2

/-- Padding on an unreachable history makes the law total. At a history
where the prescribed pool has the required size, it is left unchanged. -/
def reserveTotalPool (m : ℕ) (s : Finset V) : Finset V :=
  if m ≤ s.card then s else univ

theorem reserve_total_pool_card {m : ℕ} (h : m ≤ Fintype.card V) (s : Finset V) :
    m ≤ (reserveTotalPool m s).card := by
  by_cases hs : m ≤ s.card
  · simp [reserveTotalPool, hs]
  · simpa [reserveTotalPool, hs] using h

theorem reserve_mem_actual_pool {m : ℕ} {s : Finset V} (hs : m ≤ s.card) {a : V} :
    a ∈ reserveTotalPool m s → a ∈ s := by
  simp [reserveTotalPool, hs]

/-- The three successive pools of the octahedral part of a row. -/
structure ReserveOctaPools (V : Type*) where
  first : Finset V
  second : V → Finset V
  third : V → V → Finset V

def reserveWedgeDraw : Fin 3 → Fin 12 := ![2,1,0]
def reserveRepairFirstDraw : Fin 3 → Fin 12 := ![4,7,10]
def reserveRepairSecondDraw : Fin 3 → Fin 12 := ![5,8,11]

private def reserveHistoryVertex (fallback : V) (h : List V) (k : ℕ) : V :=
  h.reverse[k]?.getD fallback

/-- Three octahedral draws, followed by one canonical draw and two repair
draws for each wedge. The canonical positions depend only on the edge. -/
def reserveTwelvePool (m : ℕ) (fallback : V) (O : ReserveOctaPools V)
    (C : Fin 3 → Finset V) (R : Fin 3 → V → V → Finset V × (V → Finset V))
    (history : List V) : Finset V :=
  let p := reserveHistoryVertex fallback history
  match history.length with
  | 0 => reserveTotalPool m O.first
  | 1 => reserveTotalPool m (O.second (p 0))
  | 2 => reserveTotalPool m (O.third (p 0) (p 1))
  | 3 => C 0
  | 4 => reserveTotalPool m (R 0 (p 2) (p 3)).1
  | 5 => reserveTotalPool m ((R 0 (p 2) (p 3)).2 (p 4))
  | 6 => C 1
  | 7 => reserveTotalPool m (R 1 (p 1) (p 6)).1
  | 8 => reserveTotalPool m ((R 1 (p 1) (p 6)).2 (p 7))
  | 9 => C 2
  | 10 => reserveTotalPool m (R 2 (p 0) (p 9)).1
  | 11 => reserveTotalPool m ((R 2 (p 0) (p 9)).2 (p 10))
  | _ => univ

theorem reserve_twelve_pool_card {m : ℕ} (hOrder : m ≤ Fintype.card V)
    (fallback : V) (O : ReserveOctaPools V) (C : Fin 3 → Finset V)
    (R : Fin 3 → V → V → Finset V × (V → Finset V))
    (hC : ∀ i, m ≤ (C i).card) (h : List V) :
    m ≤ (reserveTwelvePool m fallback O C R h).card := by
  unfold reserveTwelvePool
  split <;> first
    | exact reserve_total_pool_card hOrder _
    | exact hC _
    | simpa using hOrder

theorem reserve_twelve_canonical_pool (m : ℕ) (fallback : V) (O : ReserveOctaPools V)
    (C : Fin 3 → Finset V) (R : Fin 3 → V → V → Finset V × (V → Finset V))
    (i : Fin 3) (h : List V) (hh : h.length = (reserveCanonicalPosition i).val) :
    reserveTwelvePool m fallback O C R h = C i := by
  fin_cases i <;> simp [reserveTwelvePool, reserveCanonicalPosition, hh]

/-- Positive mass supplies the three octahedral memberships and the
memberships in each subsequent canonical and repair pool. -/
theorem reserve_twelve_path_mem {m : ℕ} (fallback : V) (O : ReserveOctaPools V)
    (C : Fin 3 → Finset V) (R : Fin 3 → V → V → Finset V × (V → Finset V))
    (hFirst : m ≤ O.first.card)
    (hSecond : ∀ x ∈ O.first, m ≤ (O.second x).card)
    (hThird : ∀ x ∈ O.first, ∀ y ∈ O.second x, m ≤ (O.third x y).card)
    (hRepairFirst : ∀ x ∈ O.first, ∀ y ∈ O.second x, ∀ z ∈ O.third x y,
      ∀ i c, c ∈ C i → m ≤ ((R i (![z,y,x] i) c).1).card)
    (hRepairSecond : ∀ x ∈ O.first, ∀ y ∈ O.second x, ∀ z ∈ O.third x y,
      ∀ i c, c ∈ C i → ∀ a ∈ (R i (![z,y,x] i) c).1, m ≤ ((R i (![z,y,x] i) c).2 a).card)
    (path : List V) (hLen : path.length = 12)
    (hMass : reserve_joint_weight (reserve_uniform_draw (reserveTwelvePool m fallback O C R))
      [] path ≠ 0) :
    let p (k : ℕ) := path[k]?.getD fallback
    p 0 ∈ O.first ∧ p 1 ∈ O.second (p 0) ∧ p 2 ∈ O.third (p 0) (p 1) ∧
      ∀ i, p (reserveCanonicalPosition i).val ∈ C i ∧
        p (reserveRepairFirstDraw i).val ∈ (R i (p (reserveWedgeDraw i).val) (p (reserveCanonicalPosition i).val)).1 ∧
        p (reserveRepairSecondDraw i).val ∈ (R i (p (reserveWedgeDraw i).val) (p (reserveCanonicalPosition i).val)).2
          (p (reserveRepairFirstDraw i).val) := by
  intro p
  let h (k : ℕ) := (path.take k).reverse
  have hLength (k : ℕ) (hk : k ≤ 12) : (h k).length = k := by
    simpa only [h, List.length_reverse, List.length_take, hLen] using
      Nat.min_eq_left hk
  have hRead (k j : ℕ) (hj : j < k) :
      reserveHistoryVertex fallback (h k) j = p j := by
    simp [reserveHistoryVertex, h, p, hj]
  have hAt (k : ℕ) (hk : k < 12) : p k ∈ reserveTwelvePool m fallback O C R (h k) := by
    simpa only [p, h, List.append_nil] using reserve_path_mem_pool_at
      (reserveTwelvePool m fallback O C R) fallback [] path k (by rwa [hLen]) hMass
  have hx : p 0 ∈ O.first := reserve_mem_actual_pool hFirst (by
    simpa only [reserveTwelvePool, hLength 0 (by decide)] using hAt 0 (by decide))
  have hy : p 1 ∈ O.second (p 0) := reserve_mem_actual_pool (hSecond _ hx) (by
    simpa [reserveTwelvePool, hLength 1 (by decide), hRead 1 0 (by decide)] using hAt 1 (by decide))
  have hz : p 2 ∈ O.third (p 0) (p 1) := reserve_mem_actual_pool (hThird _ hx _ hy) (by
    simpa [reserveTwelvePool, hLength 2 (by decide), hRead 2 0 (by decide),
      hRead 2 1 (by decide)] using hAt 2 (by decide))
  have hc (i : Fin 3) : p (reserveCanonicalPosition i).val ∈ C i := by
    have hi := (reserveCanonicalPosition i).isLt
    simpa only [reserve_twelve_canonical_pool m fallback O C R i _ (hLength _ hi.le)] using
      hAt (reserveCanonicalPosition i).val hi
  have hw (i : Fin 3) : ![p 2,p 1,p 0] i = p (reserveWedgeDraw i).val := by
    fin_cases i <;> rfl
  have ha (i : Fin 3) :
      p (reserveRepairFirstDraw i).val ∈ (R i (p (reserveWedgeDraw i).val) (p (reserveCanonicalPosition i).val)).1 := by
    have hm := hRepairFirst _ hx _ hy _ hz i _ (hc i)
    rw [hw i] at hm
    apply reserve_mem_actual_pool hm
    fin_cases i
    · simpa [reserveRepairFirstDraw, reserveCanonicalPosition, reserveWedgeDraw, reserveTwelvePool,
        hLength 4 (by decide), hRead 4 2 (by decide), hRead 4 3 (by decide)] using hAt 4 (by decide)
    · simpa [reserveRepairFirstDraw, reserveCanonicalPosition, reserveWedgeDraw, reserveTwelvePool,
        hLength 7 (by decide), hRead 7 1 (by decide), hRead 7 6 (by decide)] using hAt 7 (by decide)
    · simpa [reserveRepairFirstDraw, reserveCanonicalPosition, reserveWedgeDraw, reserveTwelvePool,
        hLength 10 (by decide), hRead 10 0 (by decide), hRead 10 9 (by decide)] using hAt 10 (by decide)
  refine ⟨hx,hy,hz,fun i => ⟨hc i,ha i,?_⟩⟩
  have hm := hRepairSecond _ hx _ hy _ hz i _ (hc i)
  rw [hw i] at hm
  apply reserve_mem_actual_pool (hm _ (ha i))
  fin_cases i
  · simpa [reserveRepairSecondDraw, reserveRepairFirstDraw, reserveCanonicalPosition, reserveWedgeDraw,
      reserveTwelvePool, hLength 5 (by decide), hRead 5 2 (by decide), hRead 5 3 (by decide),
      hRead 5 4 (by decide)] using hAt 5 (by decide)
  · simpa [reserveRepairSecondDraw, reserveRepairFirstDraw, reserveCanonicalPosition, reserveWedgeDraw,
      reserveTwelvePool, hLength 8 (by decide), hRead 8 1 (by decide), hRead 8 6 (by decide),
      hRead 8 7 (by decide)] using hAt 8 (by decide)
  · simpa [reserveRepairSecondDraw, reserveRepairFirstDraw, reserveCanonicalPosition, reserveWedgeDraw,
      reserveTwelvePool, hLength 11 (by decide), hRead 11 0 (by decide), hRead 11 9 (by decide),
      hRead 11 10 (by decide)] using hAt 11 (by decide)

#print axioms reserve_path_mem_pool_at
#print axioms reserve_twelve_pool_card
#print axioms reserve_twelve_canonical_pool
#print axioms reserve_twelve_path_mem

end

end DLP.PaperC
