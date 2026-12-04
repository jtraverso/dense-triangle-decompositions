module

public import S2EqualityAverages

/-!
# From equality of coupled averages to pointwise missing-degree rigidity

This file consumes an actual full-support uniform coupling on a finite
bipartite relation. It proves the averaged completion inequality, tightness
on every present pair at equality, and pointwise constancy when every two
left vertices have a common right partner.  Existence of the coupling from
the graph degree hypotheses is deliberately not assumed to be proved here.
-/

@[expose] public section

namespace DLP.Structural

open scoped BigOperators

noncomputable def finiteMean {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card X

structure FullSupportUniformCoupling {U V : Type*} [Fintype U] [Fintype V]
    (R : U → V → Prop) where
  weight : U → V → ℝ
  nonneg : ∀ u v, 0 ≤ weight u v
  positive : ∀ u v, R u v → 0 < weight u v
  zero_off : ∀ u v, ¬R u v → weight u v = 0
  left_marginal : ∀ u, ∑ v, weight u v = 1 / Fintype.card U
  right_marginal : ∀ v, ∑ u, weight u v = 1 / Fintype.card V

section Coupling

variable {U V : Type*} [Fintype U] [Fintype V]
variable {R : U → V → Prop} (q : FullSupportUniformCoupling R)

theorem FullSupportUniformCoupling.weighted_left (A : U → ℝ) :
    (∑ u, ∑ v, q.weight u v * A u) = finiteMean A := by
  simp_rw [← Finset.sum_mul, q.left_marginal]
  rw [← Finset.mul_sum]
  unfold finiteMean
  ring

theorem FullSupportUniformCoupling.weighted_right (B : V → ℝ) :
    (∑ u, ∑ v, q.weight u v * B v) = finiteMean B := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, q.right_marginal]
  rw [← Finset.mul_sum]
  unfold finiteMean
  ring

theorem FullSupportUniformCoupling.total_mass [Nonempty U] :
    (∑ u, ∑ v, q.weight u v) = 1 := by
  have hcard : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [q.left_marginal, Finset.sum_const, nsmul_eq_mul, hcard]

theorem FullSupportUniformCoupling.weighted_slack [Nonempty U]
    (A : U → ℝ) (B : V → ℝ) (C : ℝ) :
    (∑ u, ∑ v, q.weight u v * (A u + B v - C)) =
      finiteMean A + finiteMean B - C := by
  have hconstant : (∑ u, ∑ v, q.weight u v * C) = C := by
    simp_rw [← Finset.sum_mul]
    rw [q.total_mass, one_mul]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [q.weighted_left, q.weighted_right, hconstant]

theorem FullSupportUniformCoupling.slack_nonneg
    (A : U → ℝ) (B : V → ℝ) (C : ℝ)
    (hbound : ∀ u v, R u v → C ≤ A u + B v) (u : U) (v : V) :
    0 ≤ q.weight u v * (A u + B v - C) := by
  classical
  by_cases huv : R u v
  · exact mul_nonneg (q.nonneg u v) (by linarith [hbound u v huv])
  · rw [q.zero_off u v huv]
    simp

/-- A uniform coupling turns pointwise completion inequalities into their mean version. -/
theorem FullSupportUniformCoupling.mean_bound (q : FullSupportUniformCoupling R) [Nonempty U]
    (A : U → ℝ) (B : V → ℝ) (C : ℝ)
    (hbound : ∀ u v, R u v → C ≤ A u + B v) :
    C ≤ finiteMean A + finiteMean B := by
  have hsum : 0 ≤ ∑ u, ∑ v, q.weight u v * (A u + B v - C) :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => q.slack_nonneg A B C hbound u v
  rw [q.weighted_slack] at hsum
  linarith

/-- Positivity on every present pair upgrades equality of means to pointwise equality. -/
theorem FullSupportUniformCoupling.edge_eq_of_mean_eq (q : FullSupportUniformCoupling R) [Nonempty U]
    (A : U → ℝ) (B : V → ℝ) (C : ℝ)
    (hbound : ∀ u v, R u v → C ≤ A u + B v)
    (heq : finiteMean A + finiteMean B = C) :
    ∀ u v, R u v → A u + B v = C := by
  have hnon := q.slack_nonneg A B C hbound
  have hsum : (∑ u, ∑ v, q.weight u v * (A u + B v - C)) = 0 := by
    rw [q.weighted_slack, heq, sub_self]
  have hrow (u : U) : (∑ v, q.weight u v * (A u + B v - C)) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => Finset.sum_nonneg fun v _ => hnon u v)).mp hsum u (Finset.mem_univ u)
  intro u v huv
  have hterm : q.weight u v * (A u + B v - C) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hnon u v)).mp
      (hrow u) v (Finset.mem_univ v)
  have hslack := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (q.positive u v huv))
  linarith

theorem finiteMean_eq_of_constant {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) (hconstant : ∀ x y, f x = f y) (x : X) :
    finiteMean f = f x := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold finiteMean
  have hsum : (∑ y, f y) = ∑ _y : X, f x := by
    apply Finset.sum_congr rfl
    intro y _
    exact hconstant y x
  rw [hsum]
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Common partners propagate the tight edge equation to each individual left vertex. -/
theorem FullSupportUniformCoupling.left_pointwise_of_mean_eq (q : FullSupportUniformCoupling R) [Nonempty U]
    (A : U → ℝ) (B : V → ℝ) (C : ℝ)
    (hbound : ∀ u v, R u v → C ≤ A u + B v)
    (heq : finiteMean A + finiteMean B = C)
    (hcommon : ∀ u u', ∃ v, R u v ∧ R u' v) :
    ∀ u, A u = finiteMean A := by
  have hedge := q.edge_eq_of_mean_eq A B C hbound heq
  have hconstant (u u' : U) : A u = A u' := by
    obtain ⟨v, huv, hu'v⟩ := hcommon u u'
    linarith [hedge u v huv, hedge u' v hu'v]
  intro u
  exact (finiteMean_eq_of_constant A hconstant u).symm

theorem FullSupportUniformCoupling.left_pointwise_of_known_mean (q : FullSupportUniformCoupling R) [Nonempty U]
    (A : U → ℝ) (B : V → ℝ) (C value : ℝ)
    (hbound : ∀ u v, R u v → C ≤ A u + B v)
    (heq : finiteMean A + finiteMean B = C)
    (hcommon : ∀ u u', ∃ v, R u v ∧ R u' v)
    (hmean : finiteMean A = value) :
    ∀ u, A u = value := by
  intro u
  rw [q.left_pointwise_of_mean_eq A B C hbound heq hcommon, hmean]

end Coupling

end DLP.Structural
