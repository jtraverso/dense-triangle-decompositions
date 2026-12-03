import ThreeBlockReserveSparseInput
import ThreeBlockReserveSparseEstimates
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace DLP.PaperC

open Finset

/-- The bounds used by the sparse two-column switch after a prefix of
at most `q` labels with no larger degree caps. -/
def reserveSparseCost (dx dy hx hy q : ℕ) : ℕ :=
  dy * (hx + q * dx + dx) + dx * (hy + q * dy + dy) + dx + dy

theorem reserve_sparse_margins_of_count_order {X Y : Type*} [Fintype X] [Fintype Y]
    (labels : List (ReserveSparseDemand X Y)) (hx hy q : ℕ)
    (capX capY : ℕ → ℕ) (hMonoX : Monotone capX) (hMonoY : Monotone capY)
    (hOrder : labels.Pairwise (fun a b => a.total ≤ b.total)) (hLen : labels.length ≤ q)
    (hCaps : ∀ d ∈ labels, d.dx ≤ capX d.total ∧ d.dy ≤ capY d.total)
    (hCost : ∀ d ∈ labels, reserveSparseCost (capX d.total) (capY d.total) hx hy q < d.total) :
    ReserveSparseMargins hx hy labels := by
  have main (todo done : List (ReserveSparseDemand X Y)) (he : done ++ todo = labels) :
      ReserveSparseMargins (hx + (done.map ReserveSparseDemand.dx).sum)
        (hy + (done.map ReserveSparseDemand.dy).sum) todo := by
    induction todo generalizing done with
    | nil => trivial
    | cons d ds ih =>
        have hAll : (done ++ d :: ds).Pairwise (fun a b : ReserveSparseDemand X Y => a.total ≤ b.total) :=
          he.symm ▸ hOrder
        have hd : d ∈ labels := he ▸ List.mem_append_right done List.mem_cons_self
        have hDone : done.length ≤ q := by
          have hh := hLen
          rw [← he, List.length_append] at hh
          omega
        have hPrev (a : ReserveSparseDemand X Y) (ha : a ∈ done) : a.total ≤ d.total :=
          (List.pairwise_append.mp hAll).2.2 a ha d List.mem_cons_self
        have hBoundX : (done.map ReserveSparseDemand.dx).sum ≤ q * capX d.total := by
          calc
            _ ≤ done.length * capX d.total := by
              simpa only [List.length_map, nsmul_eq_mul, Nat.cast_id] using
                (List.sum_le_length_nsmul (l := done.map ReserveSparseDemand.dx) (capX d.total)
                  (fun v hv => by
                    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
                    exact ((hCaps a (he ▸ List.mem_append_left _ ha)).1).trans (hMonoX (hPrev a ha))))
            _ ≤ _ := Nat.mul_le_mul_right _ hDone
        have hBoundY : (done.map ReserveSparseDemand.dy).sum ≤ q * capY d.total := by
          calc
            _ ≤ done.length * capY d.total := by
              simpa only [List.length_map, nsmul_eq_mul, Nat.cast_id] using
                (List.sum_le_length_nsmul (l := done.map ReserveSparseDemand.dy) (capY d.total)
                  (fun v hv => by
                    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
                    exact ((hCaps a (he ▸ List.mem_append_left _ ha)).2).trans (hMonoY (hPrev a ha))))
            _ ≤ _ := Nat.mul_le_mul_right _ hDone
        obtain ⟨hX,hY⟩ := hCaps d hd
        refine ⟨?_,?_⟩
        · exact (show _ ≤ reserveSparseCost (capX d.total) (capY d.total) hx hy q by
            unfold reserveSparseCost
            gcongr).trans_lt (hCost d hd)
        · have hRest := ih (done ++ [d]) (by simpa only [List.append_assoc,List.singleton_append] using he)
          simpa only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,Nat.add_assoc] using hRest
  simpa only [List.map_nil,List.sum_nil,Nat.add_zero] using main labels [] rfl

/-- The real normalized bound guarantees the integer switching inequality
for the degree caps in a sparse label's two sides. -/
theorem reserve_sparse_cost_lt (p dx dy hx hy q : ℕ) {m N W : ℝ}
    (hp : 0 < p) (hm : 0 < m) (hN : 0 < N)
    (hX : (dx : ℝ) ≤ (p : ℝ)/m + W) (hY : (dy : ℝ) ≤ (p : ℝ)/N + W)
    (hBudget : (hx : ℝ)/N + (hy : ℝ)/m + W*(hx+hy)/p +
        (2*(q : ℝ)+2)*((p : ℝ)/(m*N) + W/m + W/N + W^2/p) +
          1/m + 1/N + 2*W/p < 1) :
    reserveSparseCost dx dy hx hy q < p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hNorm := reserve_sparse_switch_expansion (W := W) (hX := (hx : ℝ))
    (hY := (hy : ℝ)) (q := (q : ℝ)) hp' hm hN
  dsimp only at hNorm
  have hCapX : 0 ≤ (p : ℝ)/m + W := (Nat.cast_nonneg _).trans hX
  have hCapY : 0 ≤ (p : ℝ)/N + W := (Nat.cast_nonneg _).trans hY
  have hBound : (reserveSparseCost dx dy hx hy q : ℝ) ≤
      ((p : ℝ)/N + W) * (hx + q*((p : ℝ)/m + W) + ((p : ℝ)/m + W)) +
      ((p : ℝ)/m + W) * (hy + q*((p : ℝ)/N + W) + ((p : ℝ)/N + W)) +
        ((p : ℝ)/m + W) + ((p : ℝ)/N + W) := by
    unfold reserveSparseCost
    push_cast
    gcongr
  have hLt := (div_lt_iff₀ hp').1 (hNorm.symm ▸ hBudget)
  rw [one_mul] at hLt
  exact_mod_cast hBound.trans_lt hLt

/-- Each prefix of the sparse stage may use the degree caps of its
current label, because increasing mass increases both caps. -/
theorem reserve_sparse_margins_from_rectangle {X Y : Type*} [Fintype X] [Fintype Y]
    (labels : List (ReserveSparseDemand X Y)) (hx hy q : ℕ) {m N W : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hW : 0 ≤ W)
    (hOrder : labels.Pairwise (fun a b => a.total ≤ b.total)) (hLen : labels.length ≤ q)
    (hCaps : ∀ d ∈ labels, (d.dx : ℝ) ≤ (d.total : ℝ)/m+W ∧
      (d.dy : ℝ) ≤ (d.total : ℝ)/N+W)
    (hPos : ∀ d ∈ labels, 0 < d.total)
    (hBudget : ∀ d ∈ labels, (hx : ℝ)/N + (hy : ℝ)/m + W*(hx+hy)/d.total +
        (2*(q : ℝ)+2)*((d.total : ℝ)/(m*N) + W/m + W/N + W^2/d.total) +
          1/m + 1/N + 2*W/d.total < 1) :
    ReserveSparseMargins hx hy labels := by
  let cap (x : ℝ) (p : ℕ) := ⌊(p : ℝ)/x + W⌋₊
  have hMon (x : ℝ) (h : 0 < x) : Monotone (cap x) := fun _ _ hp =>
    Nat.floor_mono (add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) h.le) le_rfl)
  have hFloor (x : ℝ) (h : 0 < x) (p : ℕ) :
      (cap x p : ℝ) ≤ (p : ℝ)/x+W :=
    Nat.floor_le (add_nonneg (div_nonneg (Nat.cast_nonneg _) h.le) hW)
  exact reserve_sparse_margins_of_count_order labels hx hy q (cap m) (cap N)
    (hMon m hm) (hMon N hN) hOrder hLen
    (fun d hd => ⟨Nat.le_floor (hCaps d hd).1, Nat.le_floor (hCaps d hd).2⟩)
    (fun d hd => reserve_sparse_cost_lt d.total (cap m d.total) (cap N d.total) hx hy q
      (hPos d hd) hm hN (hFloor m hm _) (hFloor N hN _) (hBudget d hd))

#print axioms reserve_sparse_margins_of_count_order
#print axioms reserve_sparse_cost_lt
#print axioms reserve_sparse_margins_from_rectangle

end DLP.PaperC
