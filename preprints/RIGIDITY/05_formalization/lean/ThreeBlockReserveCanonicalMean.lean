import ThreeBlockReserveColumnBounds

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V]

/-- Splitting a path at its first draw exposes the conditional law used
for its tail. -/
private theorem reserve_path_mean_succ (draw : List V → V → ℝ)
    (history : List V) (k : ℕ) (g : List V → ℝ) :
    (∑ path ∈ reserve_draw_paths (k + 1), reserve_joint_weight draw history path * g path) =
      ∑ x : V, draw history x *
        (∑ path ∈ reserve_draw_paths k,
          reserve_joint_weight draw (x :: history) path * g (x :: path)) := by
  rw [reserve_draw_paths, sum_image, sum_product]
  · simp only [reserve_joint_weight, Finset.mul_sum, mul_assoc]
  · intro a _ b _ h
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

/-- If the law at one draw position is the same at every preceding
history, its marginal is that law. The other draws can depend arbitrarily
on earlier outcomes, including that particular sampled vertex. -/
theorem reserve_path_fixed_marginal (draw : List V → V → ℝ)
    (hNorm : ∀ h, ∑ x : V, draw h x = 1) (law : V → ℝ) (f : Option V → ℝ)
    (k n : ℕ) (history : List V) (hk : k < n)
    (hLaw : ∀ h, h.length = history.length + k → ∀ x, draw h x = law x) :
    (∑ path ∈ reserve_draw_paths n, reserve_joint_weight draw history path * f path[k]?) =
      ∑ x : V, law x * f (some x) := by
  induction k generalizing n history with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [reserve_path_mean_succ]
    apply sum_congr rfl
    intro x _
    simp only [List.getElem?_cons_zero]
    rw [← sum_mul, reserve_joint_weight_sum draw hNorm, one_mul, hLaw history (by simp)]
  | succ k ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_succ k |>.trans hk))
    rw [reserve_path_mean_succ]
    have hTail (x : V) :
        (∑ path ∈ reserve_draw_paths n, reserve_joint_weight draw (x :: history) path *
          f (x :: path)[k+1]?) = ∑ a : V, law a * f (some a) := by
      simp only [List.getElem?_cons_succ]
      apply ih n (x :: history) (Nat.lt_of_succ_lt_succ hk)
      intro h hl a
      apply hLaw h _ a
      simpa only [List.length_cons, Nat.succ_add, Nat.add_succ] using hl
    simp_rw [hTail, ← sum_mul, hNorm, one_mul]

/-- The uniform choice from every nonempty pool has total mass one. -/
theorem reserve_uniform_draw_normalized (pool : List V → Finset V)
    (hPool : ∀ h, 0 < (pool h).card) (history : List V) :
    (∑ x : V, reserve_uniform_draw pool history x) = 1 := by
  have hfilter : (univ.filter fun x => x ∈ pool history) = pool history := by
    ext x
    simp
  simp only [reserve_uniform_draw, ← sum_filter, hfilter, sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast (hPool history).ne')

/-- For each row, the designated canonical draw may have a different
position, provided its candidate pool is the same set for the missing
edge. Its expected contribution is then independent of the input row. -/
theorem reserve_canonical_pool_mean (pool : List V → Finset V)
    (hPool : ∀ h, 0 < (pool h).card) (C : Finset V)
    (f : Option V → ℝ) (k n : ℕ) (hk : k < n)
    (hCanonical : ∀ h, h.length = k → pool h = C) :
    (∑ path ∈ reserve_draw_paths n, reserve_joint_weight (reserve_uniform_draw pool) [] path *
      f path[k]?) = ∑ a ∈ C, (1 / (C.card : ℝ)) * f (some a) := by
  let law (a : V) : ℝ := if a ∈ C then 1 / (C.card : ℝ) else 0
  have hl (h : List V) (hh : h.length = ([] : List V).length + k) (a : V) :
      reserve_uniform_draw pool h a = law a := by
    simp [reserve_uniform_draw, law, hCanonical h (by simpa using hh)]
  rw [reserve_path_fixed_marginal (reserve_uniform_draw pool)
    (reserve_uniform_draw_normalized pool hPool) law f k n [] hk hl]
  simp only [law, ite_mul, zero_mul, ← sum_filter]
  congr 1
  ext x
  simp

/-- Complete the finite draw law on histories that the geometric rules
never reach. Use the actual candidate pool at every valid history. -/
def reserveGuardedPool (valid : List V → Prop) (pool : List V → Finset V)
    (h : List V) : Finset V :=
  if valid h then pool h else univ

theorem reserve_guarded_pool_card (valid : List V → Prop) (pool : List V → Finset V)
    {m : ℕ} (hOrder : m ≤ Fintype.card V)
    (hPool : ∀ h, valid h → m ≤ (pool h).card) (h : List V) :
    m ≤ (reserveGuardedPool valid pool h).card := by
  by_cases h' : valid h
  · simpa [reserveGuardedPool, h'] using hPool h h'
  · simpa [reserveGuardedPool, h'] using hOrder

/-- A path of nonzero mass never uses the default pool if it starts
valid and each draw from an actual pool preserves validity. -/
theorem reserve_guarded_path_valid (valid : List V → Prop) (pool : List V → Finset V)
    (hStep : ∀ h, valid h → ∀ a ∈ pool h, valid (a :: h)) (history path : List V)
    (hInit : valid history)
    (hPath : reserve_joint_weight (reserve_uniform_draw (reserveGuardedPool valid pool))
      history path ≠ 0) :
    valid (path.reverse ++ history) := by
  induction path generalizing history with
  | nil => simpa using hInit
  | cons a tail ih =>
    rw [reserve_joint_weight, mul_ne_zero_iff] at hPath
    have ha : a ∈ pool history := by
      by_contra hp
      exact hPath.1 (by simp [reserve_uniform_draw, reserveGuardedPool, hInit, hp])
    have hTail := ih (a :: history) (hStep history hInit a ha) hPath.2
    simpa [List.reverse_cons, List.append_assoc] using hTail

#print axioms reserve_path_fixed_marginal
#print axioms reserve_uniform_draw_normalized
#print axioms reserve_canonical_pool_mean
#print axioms reserve_guarded_pool_card
#print axioms reserve_guarded_path_valid

end

end DLP.PaperC
