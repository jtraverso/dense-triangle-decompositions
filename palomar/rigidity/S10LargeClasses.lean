module

public import S2GraphBridge

/-!
# The S10 structural bounds force all four Lee classes to be large

Only the zero class is initially known to be large. The other classes are
proved large by constructing couplings on the three classes available in a
hypothetical small-class configuration. No averaged inequalities or local
regularity are postulated.
-/

@[expose] public section

namespace DLP.S10LargeClasses

open scoped BigOperators
open DLP.Structural DLP.S2GraphBridge

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (colour : V → Fin 4)

/-- The actual Lee counts before any large-class conclusion is available. -/
structure WeakLeeData where
  D : ℕ
  M : ℕ
  missing : ∀ u : V, (Finset.univ.filter fun v => ¬G.Adj u v).card ≤ D
  completion : ∀ i j (u : ColourClass colour i) (v : ColourClass colour j),
    G.Adj u.val v.val →
    (Finset.univ.filter fun w : ColourClass colour (leeCompletion i j) =>
      G.Adj u.val w.val ∧ G.Adj v.val w.val).card ≤ M

theorem weak_sum_missingCount_le (h : WeakLeeData G colour) (u : V) :
    (∑ j, missingCount G colour u j) ≤ h.D := by
  rw [sum_missingCount, Finset.sum_boole]
  exact_mod_cast h.missing u

theorem weak_missingCount_le (h : WeakLeeData G colour) (u : V) (j : Fin 4) :
    missingCount G colour u j ≤ h.D := by
  exact le_trans
    (Finset.single_le_sum (f := fun k => missingCount G colour u k)
      (fun k _ => missingCount_nonneg G colour u k) (Finset.mem_univ j))
    (weak_sum_missingCount_le G colour h u)

theorem weak_missingMean_row_budget (h : WeakLeeData G colour) (i : Fin 4)
    (hi : 0 < Fintype.card (ColourClass colour i)) :
    (∑ j, missingMean G colour i j) ≤ h.D := by
  have hpos : 0 < (Fintype.card (ColourClass colour i) : ℝ) := by exact_mod_cast hi
  unfold missingMean finiteMean
  rw [← Finset.sum_div, Finset.sum_comm]
  apply (div_le_iff₀ hpos).mpr
  calc
    (∑ u : ColourClass colour i, ∑ j, missingCount G colour u.val j) ≤
        ∑ _u : ColourClass colour i, (h.D : ℝ) :=
      Finset.sum_le_sum (fun u _ => weak_sum_missingCount_le G colour h u.val)
    _ = (h.D : ℝ) * Fintype.card (ColourClass colour i) := by simp; ring

theorem weak_completion_pair_bound (h : WeakLeeData G colour)
    (i j : Fin 4) (u : ColourClass colour i) (v : ColourClass colour j)
    (huv : G.Adj u.val v.val) :
    classCount colour (leeCompletion i j) - h.M ≤
      missingCount G colour u.val (leeCompletion i j) +
        missingCount G colour v.val (leeCompletion i j) := by
  let k := leeCompletion i j
  have hp (w : ColourClass colour k) : (1 : ℝ) ≤
      (if ¬G.Adj u.val w.val then 1 else 0) +
      (if ¬G.Adj v.val w.val then 1 else 0) +
      (if G.Adj u.val w.val ∧ G.Adj v.val w.val then 1 else 0) := by
    by_cases hu : G.Adj u.val w.val <;> by_cases hv : G.Adj v.val w.val <;> simp [hu, hv]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (ColourClass colour k)))
    (fun w _ => hp w)
  have hb : (∑ w : ColourClass colour k,
      if G.Adj u.val w.val ∧ G.Adj v.val w.val then (1 : ℝ) else 0) ≤ h.M := by
    have hb' : ((Finset.univ.filter fun w : ColourClass colour k =>
        G.Adj u.val w.val ∧ G.Adj v.val w.val).card : ℝ) ≤ (h.M : ℝ) := by
      exact_mod_cast h.completion i j u v huv
    simpa using hb'
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hs
  change (Fintype.card (ColourClass colour k) : ℝ) ≤
    missingCount G colour u.val k + missingCount G colour v.val k + _ at hs
  change (Fintype.card (ColourClass colour k) : ℝ) - h.M ≤ _
  linarith

/-- Coupling is needed only for the two selected large classes. -/
theorem weak_completion_mean_bound (h : WeakLeeData G colour) (i j : Fin 4)
    (hi : 2 * h.D < Fintype.card (ColourClass colour i))
    (hj : 2 * h.D < Fintype.card (ColourClass colour j)) :
    classCount colour (leeCompletion i j) - h.M ≤
      missingMean G colour i (leeCompletion i j) +
        missingMean G colour j (leeCompletion i j) := by
  classical
  have : Nonempty (ColourClass colour i) := Fintype.card_pos_iff.mp (by omega)
  let R : ColourClass colour i → ColourClass colour j → Prop := fun u v => G.Adj u.val v.val
  have hrow (u : ColourClass colour i) :
      (Finset.univ.filter fun v : ColourClass colour j => ¬R u v).card ≤ h.D := by
    have hb := weak_missingCount_le G colour h u.val j
    rw [missingCount_eq_card] at hb
    exact_mod_cast hb
  have hcol (v : ColourClass colour j) :
      (Finset.univ.filter fun u : ColourClass colour i => ¬R u v).card ≤ h.D := by
    have hb := weak_missingCount_le G colour h v.val i
    rw [missingCount_eq_card] at hb
    have hb' : (Finset.univ.filter fun u : ColourClass colour i => ¬G.Adj v.val u.val).card ≤ h.D := by
      exact_mod_cast hb
    simpa only [R, G.adj_comm] using hb'
  obtain ⟨q⟩ := fullSupportUniformCoupling_of_missing_bound R h.D hi hj hrow hcol
  exact q.mean_bound
    (fun u => missingCount G colour u.val (leeCompletion i j))
    (fun v => missingCount G colour v.val (leeCompletion i j))
    (classCount colour (leeCompletion i j) - h.M)
    (weak_completion_pair_bound G colour h i j)

theorem two_entries_le_sum (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (i j : Fin 4) (hij : i ≠ j) : x i + x j ≤ ∑ k, x k := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, j} : Finset (Fin 4))) (fun k _ _ => hx k)
  simpa [hij] using hs

theorem three_entries_le_sum (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    x i + x j + x k ≤ ∑ l, x l := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i, j, k} : Finset (Fin 4))) (fun l _ _ => hx l)
  simpa [hij, hik, hjk, add_assoc] using hs

/-- Five actual coupled completion inequalities fit inside three row budgets. -/
theorem three_large_mass_bound (h : WeakLeeData G colour) (i j : Fin 4)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j)
    (h0 : 2 * h.D < Fintype.card (ColourClass colour 0))
    (hi : 2 * h.D < Fintype.card (ColourClass colour i))
    (hj : 2 * h.D < Fintype.card (ColourClass colour j)) :
    3 * classCount colour 0 + 2 * classCount colour i + 2 * classCount colour j ≤
      6 * (h.D : ℝ) + 7 * h.M := by
  have p00 := weak_completion_mean_bound G colour h 0 0 h0 h0
  have pii := weak_completion_mean_bound G colour h i i hi hi
  have pjj := weak_completion_mean_bound G colour h j j hj hj
  have p0i := weak_completion_mean_bound G colour h 0 i h0 hi
  have p0j := weak_completion_mean_bound G colour h 0 j h0 hj
  simp only [leeCompletion, hi0, hj0, Ne.symm hi0, Ne.symm hj0,
    ite_false, ite_true] at p00 pii pjj p0i p0j
  have r0 := weak_missingMean_row_budget G colour h 0 (by omega)
  have ri := weak_missingMean_row_budget G colour h i (by omega)
  have rj := weak_missingMean_row_budget G colour h j (by omega)
  have s0 := three_entries_le_sum (missingMean G colour 0)
    (missingMean_nonneg G colour 0) 0 i j (Ne.symm hi0) (Ne.symm hj0) hij
  have si := two_entries_le_sum (missingMean G colour i)
    (missingMean_nonneg G colour i) 0 i (Ne.symm hi0)
  have sj := two_entries_le_sum (missingMean G colour j)
    (missingMean_nonneg G colour j) 0 j (Ne.symm hj0)
  linarith

/-- The structural S10 class bounds force every class to exceed `2 * D`.
Empty positive classes are excluded by the same argument, so nonemptiness
is not an additional input. -/
theorem all_classes_large (h : WeakLeeData G colour)
    (hzero : 3 * h.D < Fintype.card (ColourClass colour 0))
    (hupper : ∀ i, Fintype.card (ColourClass colour i) ≤ h.M + 2 * h.D)
    (hpairs : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      Fintype.card V ≤ Fintype.card (ColourClass colour i) +
        Fintype.card (ColourClass colour j) + 2 * h.M + 3 * h.D)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hdense : 12 * h.D < Fintype.card V) :
    ∀ i, 2 * h.D < Fintype.card (ColourClass colour i) := by
  have hzero' : 2 * h.D < Fintype.card (ColourClass colour 0) := by omega
  have hsep : 2 * h.M + 7 * h.D < Fintype.card V := by omega
  have hr : 3 * (h.M : ℝ) + 6 * h.D < Fintype.card V := by exact_mod_cast hregion
  have hDnon : (0 : ℝ) ≤ h.D := Nat.cast_nonneg _
  have hu (i : Fin 4) : classCount colour i ≤ (h.M : ℝ) + 2 * h.D := by
    unfold classCount
    exact_mod_cast hupper i
  have htotal := sum_classCount colour
  norm_num [Fin.sum_univ_succ] at htotal
  intro k
  by_cases hk0 : k = 0
  · subst k
    exact hzero'
  by_contra hn
  have hsmall : Fintype.card (ColourClass colour k) ≤ 2 * h.D := by omega
  have hsmallr : classCount colour k ≤ 2 * (h.D : ℝ) := by
    unfold classCount
    exact_mod_cast hsmall
  have hother (i : Fin 4) (hi0 : i ≠ 0) (hik : i ≠ k) :
      2 * h.D < Fintype.card (ColourClass colour i) := by
    have hp := hpairs k i hk0 hi0 (Ne.symm hik)
    omega
  have hfalse (i j : Fin 4) (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hij : i ≠ j)
      (hik : i ≠ k) (hjk : j ≠ k)
      (hsum : classCount colour 0 + classCount colour k + classCount colour i +
        classCount colour j = (Fintype.card V : ℝ)) : False := by
    have hm := three_large_mass_bound G colour h i j hi0 hj0 hij hzero'
      (hother i hi0 hik) (hother j hj0 hjk)
    have hui := hu i
    have huj := hu j
    linarith
  fin_cases k
  · exact hk0 rfl
  · exact hfalse 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num at htotal ⊢; linarith)
  · exact hfalse 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num at htotal ⊢; linarith)
  · exact hfalse 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num at htotal ⊢; linarith)

/-- Concrete adapter to the S2 theorem: the large-class field is proved,
while the original missing and completion bounds are preserved exactly. -/
def leeData_of_structural_bounds (h : WeakLeeData G colour)
    (hzero : 3 * h.D < Fintype.card (ColourClass colour 0))
    (hupper : ∀ i, Fintype.card (ColourClass colour i) ≤ h.M + 2 * h.D)
    (hpairs : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      Fintype.card V ≤ Fintype.card (ColourClass colour i) +
        Fintype.card (ColourClass colour j) + 2 * h.M + 3 * h.D)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hdense : 12 * h.D < Fintype.card V) : LeeData G colour where
  D := h.D
  M := h.M
  large := all_classes_large G colour h hzero hupper hpairs hregion hdense
  missing := h.missing
  completion := h.completion

end DLP.S10LargeClasses
