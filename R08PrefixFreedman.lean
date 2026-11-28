module

public import R08FreedmanInterface

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom DLP.Imported.NashWilliams.Freedman

variable {n : ℕ} {A : Type*} [Fintype A]

/-- Stop an exposure martingale at the deterministic index t while
retaining exactly the original finite product law. -/
theorem cappedExposure_martingale {P : Fin n → A → ℝ}
    {X : ℕ → (Fin n → A) → ℝ} (hP : IsPMF P) (hX : IsExposureMartingale P X) (t : ℕ) :
    IsExposureMartingale P (fun k => X (min k t)) := by
  refine ⟨fun k ω ω' h => hX.1 _ ω ω' (fun i hi => h i (hi.trans_le (Nat.min_le_left ..))),?_⟩
  intro i ω
  by_cases hi : i.val < t
  · simpa only [Nat.min_eq_left hi.le,Nat.min_eq_left (by omega : i.val+1 ≤ t)] using hX.2 i ω
  · have hi' : t ≤ i.val := by omega
    have hsame (a : A) : X t (Function.update ω i a) = X t ω := (hX.1 t).update i hi' ω a
    simp only [Nat.min_eq_right hi',Nat.min_eq_right (by omega : t ≤ i.val+1),hsame,
      ← sum_mul,hP.2 i,one_mul]

/-- Each prefix gets the same two-sided bound as the terminal time.
Freezing uses the original law and does not condition on later steps. -/
theorem freedman_at_prefix {P : Fin n → A → ℝ}
    {X : ℕ → (Fin n → A) → ℝ} (hP : IsPMF P) (hX : IsExposureMartingale P X)
    {t : ℕ} (ht : t ≤ n) {C s lam : ℝ} (hC : 0 < C) (hs : 0 < s) (hlam : 0 < lam)
    (hinc : ∀ (i : Fin n) ω a, P i a ≠ 0 →
      |X (i+1) (Function.update ω i a)-X i ω| ≤ C)
    (hacc : ∀ (i : Fin n) ω, ∑ j : Fin n with j ≤ i, condAbsInc P X j ω ≤ s) :
    pProb P (fun ω => lam ≤ |X t ω-X 0 ω|) ≤
      2*Real.exp (-(lam^2/(2*C*(lam+s)))) := by
  classical
  let Y (k : ℕ) := X (min k t)
  have hstep (i : Fin n) ω a :
      Y (i+1) (Function.update ω i a)-Y i ω =
        if i.val < t then X (i+1) (Function.update ω i a)-X i ω else 0 := by
    unfold Y
    split_ifs with hi
    · rw [Nat.min_eq_left hi.le,Nat.min_eq_left (by omega : i.val+1 ≤ t)]
    · have hi' : t ≤ i.val := by omega
      rw [Nat.min_eq_right hi',Nat.min_eq_right (by omega : t ≤ i.val+1),
        (hX.1 t).update i hi' ω a,sub_self]
  have hcond (i : Fin n) (ω : Fin n → A) : condAbsInc P Y i ω ≤ condAbsInc P X i ω := by
    unfold condAbsInc
    apply sum_le_sum
    intro a _
    rw [hstep]
    split
    · exact le_rfl
    · rw [abs_zero,mul_zero]
      exact mul_nonneg (hP.1 i a) (abs_nonneg _)
  have htail := freedman_two_sided (G := fun _ _ => True) hP (cappedExposure_martingale hP hX t)
    (fun _ _ _ _ => rfl) C s lam hC hs hlam
    (fun i ω _ a ha => by rw [hstep]; split; exact hinc i ω a ha; simpa using hC.le)
    (fun i ω _ => (sum_le_sum (fun j _ => hcond j ω)).trans (hacc i ω))
  simpa only [Nat.min_eq_right ht,Nat.zero_min,implies_true,and_true,Y] using htail

/-- Union bound over every row and every prefix of the same trajectory. -/
theorem freedman_all_rows_prefixes {I : Type*} (rows : Finset I) {P : Fin n → A → ℝ}
    (X : I → ℕ → (Fin n → A) → ℝ) (hP : IsPMF P)
    (hX : ∀ e ∈ rows, IsExposureMartingale P (X e))
    {C s lam : ℝ} (hC : 0 < C) (hs : 0 < s) (hlam : 0 < lam)
    (hinc : ∀ e ∈ rows, ∀ (i : Fin n) ω a, P i a ≠ 0 →
      |X e (i+1) (Function.update ω i a)-X e i ω| ≤ C)
    (hacc : ∀ e ∈ rows, ∀ (i : Fin n) ω, ∑ j : Fin n with j ≤ i, condAbsInc P (X e) j ω ≤ s) :
    pProb P (fun ω => ∃ e ∈ rows, ∃ j ≤ n, lam ≤ |X e j ω-X e 0 ω|) ≤
      ((rows.card : ℝ)*(n+1))*(2*Real.exp (-(lam^2/(2*C*(lam+s))))) := by
  classical
  let A := rows ×ˢ (range (n+1))
  let event (p : I × ℕ) (ω : Fin n → _) := lam ≤ |X p.1 p.2 ω-X p.1 0 ω|
  have hincl (ω : Fin n → _) :
      (∃ e ∈ rows, ∃ j ≤ n, lam ≤ |X e j ω-X e 0 ω|) → ∃ p ∈ A, event p ω := by
    rintro ⟨e,he,j,hj,h⟩
    exact ⟨(e,j),mem_product.mpr ⟨he,mem_range.mpr (by omega)⟩,h⟩
  refine (pProb_mono hP hincl).trans ((pProb_exists_le hP A event).trans ?_)
  calc
    _ ≤ ∑ _ ∈ A, 2*Real.exp (-(lam^2/(2*C*(lam+s)))) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨he,hj⟩ := mem_product.mp hp
      exact freedman_at_prefix hP (hX p.1 he) (by have := mem_range.mp hj; omega)
        hC hs hlam (hinc p.1 he) (hacc p.1 he)
    _ = _ := by simp [A,card_product,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add]

end DLP.Round8

#print axioms DLP.Round8.cappedExposure_martingale
#print axioms DLP.Round8.freedman_at_prefix
#print axioms DLP.Round8.freedman_all_rows_prefixes
