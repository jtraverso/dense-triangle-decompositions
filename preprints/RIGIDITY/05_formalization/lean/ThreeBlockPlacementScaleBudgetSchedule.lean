import ThreeBlockPlacementScaleBudget
import ThreeBlockPlacementInitialPhase

namespace DLP.PaperC

open scoped Classical

/-- The count cutoff in the preliminary phase can be integral. The
later switch estimates need only its lower bound. -/
theorem placement_choose_integral_scale_budget (q W : ℕ) :
    ∃ A : ℕ, 0 < A ∧ ∀ F₀ : ℕ,
      ∃ (m₀ b₀ δ ε : ℝ), 0 < m₀ ∧ 0 < b₀ ∧ 0 < δ ∧ 0 < ε ∧
        ∀ m b e : ℝ, m₀ ≤ m → b₀ ≤ b → e ≤ ε →
          1/m+W/b+2*(2*(e+F₀/m)+2*(W/(A : ℝ)+W*F₀/b)+(4*(q : ℝ)+2)*(δ+2*(W/m)+W^2/b)) < 1 := by
  obtain ⟨a,ha,hB⟩ := placement_choose_scale_budget (W : ℝ) (q : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let A := ⌈a⌉₊
  have hA : a ≤ (A : ℝ) := Nat.le_ceil _
  refine ⟨A,Nat.cast_pos.mp (ha.trans_le hA),?_⟩
  intro F₀
  obtain ⟨m₀,b₀,δ,ε,hm,hb,hδ,hε,hBound⟩ := hB F₀ (Nat.cast_nonneg _)
  refine ⟨m₀,b₀,δ,ε,hm,hb,hδ,hε,?_⟩
  intro m b e hM hCount he
  have hAw : (W : ℝ)/(A : ℝ) ≤ (W : ℝ)/a :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha hA
  linarith only [hAw,he,hBound m b hM hCount]

/-- Preselect the absolute count gaps so that each upper endpoint works
for both the preliminary phase and all subsequent scales. -/
theorem placement_choose_joint_count_schedule (q H : ℕ) (W : ℕ → ℕ) :
    ∃ (a A : ℕ → ℕ), a 0 = 2 ∧ StrictMono a ∧
      (∀ i, let b := a i; let b' := a (i+1); let F₀ := 2*(q*b)+q*(A b+W b);
        0 < A b ∧ placement_initial_count_bound q H (A b) (W b) b < b' ∧
        ∃ (m₀ b₀ δ ε : ℝ), 0 < m₀ ∧ 0 < b₀ ∧ 0 < δ ∧ 0 < ε ∧ b₀ ≤ (b' : ℝ) ∧
          ∀ m e : ℝ, m₀ ≤ m → e ≤ ε →
            1/m+W b/b₀+2*(2*(e+F₀/m)+2*(W b/(A b : ℝ)+W b*F₀/b₀)+
              (4*(q : ℝ)+2)*(δ+2*((W b : ℝ)/m)+(W b : ℝ)^2/b₀)) < 1) ∧
      ∀ values : Finset ℕ, values.card ≤ q →
        ∃ i ≤ q, ∀ p ∈ values, p < a i ∨ a (i+1) ≤ p := by
  choose A hA hBudget using (fun b => placement_choose_integral_scale_budget q (W b))
  let F₀ (b : ℕ) := 2*(q*b)+q*(A b+W b)
  have hEach (b : ℕ) := hBudget b (F₀ b)
  choose m z δ ε hm hz hδ hε hCosts using hEach
  let needed (b : ℕ) := max (placement_initial_count_bound q H (A b) (W b) b) ⌈z b⌉₊
  obtain ⟨a,hZero,hStrict,hNeeded,hGap⟩ := placement_choose_absolute_count_window q needed
  refine ⟨a,A,hZero,hStrict,?_,hGap⟩
  intro i
  let b := a i
  have hNeed : needed b < a (i+1) := hNeeded i
  have hInitial := (le_max_left (placement_initial_count_bound q H (A b) (W b) b) ⌈z b⌉₊).trans_lt hNeed
  have hCount : z b ≤ (a (i+1) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hNeed.le))
  exact ⟨hA b,hInitial,m b,z b,δ b,ε b,hm b,hz b,hδ b,hε b,hCount,
    fun n e hn he => hCosts b n (z b) e hn le_rfl he⟩

#print axioms placement_choose_joint_count_schedule

end DLP.PaperC
