import ThreeBlockReserveTransfer
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

/-- At a fixed target triangle, pinning input vertices leaves only the
unpinned coordinates available to the input triangle. -/
theorem reserve_pinned_input_count {V : Type*} [Fintype V]
    (full : Finset (Fin 3 → V)) (pinned : Finset (Fin 3)) (value : Fin 3 → V) :
    (full.filter fun f => ∀ i ∈ pinned, f i = value i).card ≤
      (Fintype.card V) ^ (3 - pinned.card) := by
  let inputs := full.filter fun f => ∀ i ∈ pinned, f i = value i
  let restrict (f : ↥inputs) : ↥pinnedᶜ → V := fun i => f.val i
  have hinj : Function.Injective restrict := by
    intro f g he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ pinned
    · have hf := (mem_filter.mp f.property).2 i hi
      have hg := (mem_filter.mp g.property).2 i hi
      exact hf.trans hg.symm
    · exact congrFun he ⟨i, mem_compl.mpr hi⟩
  have hc := Fintype.card_le_of_injective restrict hinj
  rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin] at hc

/-- The absolute column sum of a sum of replacement terms is bounded by
the sum of their point bounds times their support bounds. -/
theorem reserve_column_bound_of_terms {T J : Type*} (full : Finset T) (terms : Finset J)
    (entry : J → T → ℝ) (size : J → ℕ) (point : J → ℝ)
    (hSize : ∀ j ∈ terms, (full.filter fun t => entry j t ≠ 0).card ≤ size j)
    (hPoint : ∀ j ∈ terms, ∀ t ∈ full, |entry j t| ≤ point j)
    (hNonneg : ∀ j ∈ terms, 0 ≤ point j) :
    ∑ t ∈ full, |∑ j ∈ terms, entry j t| ≤
      ∑ j ∈ terms, (size j : ℝ) * point j := by
  calc
    _ ≤ ∑ t ∈ full, ∑ j ∈ terms, |entry j t| :=
      sum_le_sum (fun t _ => abs_sum_le_sum_abs _ _)
    _ = ∑ j ∈ terms, ∑ t ∈ full, |entry j t| := sum_comm
    _ ≤ ∑ j ∈ terms, (size j : ℝ) * point j := by
      apply sum_le_sum
      intro j hj
      have hRestrict : (∑ t ∈ full.filter (fun t => entry j t ≠ 0), |entry j t|) =
          ∑ t ∈ full, |entry j t| := by
        rw [sum_filter]
        apply sum_congr rfl
        intro t _
        by_cases h : entry j t = 0 <;> simp [h]
      rw [← hRestrict]
      calc
        _ ≤ ∑ _t ∈ full.filter (fun t => entry j t ≠ 0), point j :=
          sum_le_sum (fun t ht => hPoint j hj t (mem_filter.mp ht).1)
        _ = ((full.filter fun t => entry j t ≠ 0).card : ℝ) * point j := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (size j : ℝ) * point j :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSize j hj) (hNonneg j hj)

/-- At a fixed target triangle, the number of possible input triangles
and the reciprocal point bound for their free coordinates cancel. -/
theorem reserve_column_bound_from_inheritance {V J : Type*} [Fintype V]
    (full : Finset (Fin 3 → V)) (terms : Finset J) (entry : J → (Fin 3 → V) → ℝ)
    (pinned : J → Finset (Fin 3)) (value : J → Fin 3 → V) {B : ℝ}
    (hn : 0 < Fintype.card V) (hB : 0 ≤ B)
    (hInherited : ∀ j ∈ terms, ∀ t ∈ full, entry j t ≠ 0 →
      ∀ i ∈ pinned j, t i = value j i)
    (hProb : ∀ j ∈ terms, ∀ t ∈ full, |entry j t| ≤
      B / (Fintype.card V : ℝ) ^ (3 - (pinned j).card)) :
    ∑ t ∈ full, |∑ j ∈ terms, entry j t| ≤ (terms.card : ℝ) * B := by
  have hnR : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  let size (j : J) := (Fintype.card V) ^ (3 - (pinned j).card)
  let point (j : J) := B / (Fintype.card V : ℝ) ^ (3 - (pinned j).card)
  have hSize (j : J) (hj : j ∈ terms) :
      (full.filter fun t => entry j t ≠ 0).card ≤ size j := by
    have hs : (full.filter fun t => entry j t ≠ 0) ⊆
        full.filter (fun t => ∀ i ∈ pinned j, t i = value j i) := by
      intro t ht
      obtain ⟨htF, htN⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨htF,hInherited j hj t htF htN⟩
    exact (card_le_card hs).trans (reserve_pinned_input_count full (pinned j) (value j))
  refine (reserve_column_bound_of_terms full terms entry size point hSize hProb
    (fun _ _ => div_nonneg hB (pow_nonneg hnR.le _))).trans ?_
  calc
    (∑ j ∈ terms, (size j : ℝ) * point j) = ∑ _j ∈ terms, B := by
      apply sum_congr rfl
      intro j _
      dsimp [size,point]
      push_cast
      exact mul_div_cancel₀ B (pow_ne_zero _ hnR.ne')
    _ = (terms.card : ℝ) * B := by simp
    _ ≤ (terms.card : ℝ) * B := le_rfl

/-- The number of prescribed values in a list of draws. -/
def reserve_prescribed_count {V : Type*} : List (Option V) → ℕ
  | [] => 0
  | none :: rest => reserve_prescribed_count rest
  | some _ :: rest => reserve_prescribed_count rest + 1

/-- The mass of the prescribed outcomes under successive finite draws.
The next draw may depend on the entire history. -/
def reserve_prescribed_mass {V : Type*} [Fintype V] (draw : List V → V → ℝ) :
    List (Option V) → List V → ℝ
  | [], _ => 1
  | none :: rest, history =>
      ∑ x : V, draw history x * reserve_prescribed_mass draw rest (x :: history)
  | some x :: rest, history =>
      draw history x * reserve_prescribed_mass draw rest (x :: history)

/-- A conditional point bound multiplies once for each prescribed outcome.
The unconstrained draws contribute at most one, even with history dependence. -/
theorem reserve_prescribed_mass_bound {V : Type*} [Fintype V] (draw : List V → V → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hNonneg : ∀ history x, 0 ≤ draw history x)
    (hNorm : ∀ history, ∑ x : V, draw history x ≤ 1)
    (hPoint : ∀ history x, draw history x ≤ p)
    (specification : List (Option V)) (history : List V) :
    0 ≤ reserve_prescribed_mass draw specification history ∧
      reserve_prescribed_mass draw specification history ≤
        p ^ reserve_prescribed_count specification := by
  induction specification generalizing history with
  | nil => simp [reserve_prescribed_mass, reserve_prescribed_count]
  | cons condition rest ih =>
    cases condition with
    | none =>
      simp only [reserve_prescribed_mass, reserve_prescribed_count]
      refine ⟨sum_nonneg (fun x _ => mul_nonneg (hNonneg history x) (ih (x :: history)).1), ?_⟩
      calc
        _ ≤ ∑ x : V, draw history x * p ^ reserve_prescribed_count rest :=
          sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ih (x :: history)).2 (hNonneg history x))
        _ = (∑ x : V, draw history x) * p ^ reserve_prescribed_count rest := by rw [sum_mul]
        _ ≤ 1 * p ^ reserve_prescribed_count rest :=
          mul_le_mul_of_nonneg_right (hNorm history) (pow_nonneg hp _)
        _ = _ := one_mul _
    | some x =>
      simp only [reserve_prescribed_mass, reserve_prescribed_count]
      refine ⟨mul_nonneg (hNonneg history x) (ih (x :: history)).1, ?_⟩
      rw [pow_succ, mul_comm _ p]
      exact mul_le_mul (hPoint history x) (ih (x :: history)).2
        (ih (x :: history)).1 hp

/-- Uniform choice from a pool chosen using the previous draws. -/
def reserve_uniform_draw {V : Type*} (pool : List V → Finset V)
    (history : List V) (x : V) : ℝ :=
  if x ∈ pool history then 1 / ((pool history).card : ℝ) else 0

/-- The clone-pool lower bound gives a reciprocal factor for each
specified clone, even when later pools depend on earlier choices. -/
theorem reserve_uniform_prescribed_mass_bound {V : Type*} [Fintype V]
    (pool : List V → Finset V) {m : ℕ} (hm : 0 < m)
    (hPool : ∀ history, m ≤ (pool history).card)
    (specification : List (Option V)) (history : List V) :
    reserve_prescribed_mass (reserve_uniform_draw pool) specification history ≤
      (1 / (m : ℝ)) ^ reserve_prescribed_count specification := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hpos (p : List V) : 0 < ((pool p).card : ℝ) := by
    exact_mod_cast hm.trans_le (hPool p)
  have hNonneg (p : List V) (x : V) : 0 ≤ reserve_uniform_draw pool p x := by
    unfold reserve_uniform_draw
    split
    · exact one_div_nonneg.mpr (hpos p).le
    · exact le_rfl
  have hNorm (p : List V) : ∑ x : V, reserve_uniform_draw pool p x ≤ 1 := by
    have hfilter : (univ.filter fun x => x ∈ pool p) = pool p := by ext x; simp
    simp only [reserve_uniform_draw, ← sum_filter, hfilter, sum_const, nsmul_eq_mul]
    rw [mul_one_div_cancel (ne_of_gt (hpos p))]
  have hPoint (p : List V) (x : V) : reserve_uniform_draw pool p x ≤ 1 / (m : ℝ) := by
    unfold reserve_uniform_draw
    split
    · exact one_div_le_one_div_of_le hmR (by exact_mod_cast hPool p)
    · exact one_div_nonneg.mpr hmR.le
  exact (reserve_prescribed_mass_bound (reserve_uniform_draw pool)
    (one_div_nonneg.mpr hmR.le) hNonneg hNorm hPoint specification history).2

/-- All paths of a prescribed length in the finite draw space. -/
def reserve_draw_paths {V : Type*} [Fintype V] : ℕ → Finset (List V)
  | 0 => {[]}
  | k + 1 => (univ ×ˢ reserve_draw_paths k).image (fun p => p.1 :: p.2)

def reserve_joint_weight {V : Type*} (draw : List V → V → ℝ) :
    List V → List V → ℝ
  | _, [] => 1
  | history, x :: rest => draw history x * reserve_joint_weight draw (x :: history) rest

def reserve_path_agrees {V : Type*} : List (Option V) → List V → Prop
  | [], [] => True
  | none :: spec, _ :: rest => reserve_path_agrees spec rest
  | some x :: spec, y :: rest => y = x ∧ reserve_path_agrees spec rest
  | _, _ => False

private theorem reserve_cons_injective {V : Type*} :
    Function.Injective (fun p : V × List V => p.1 :: p.2) := by
  intro p q he
  exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2

/-- Normalized choices give a finite probability distribution on paths,
with arbitrary dependence on the history. -/
theorem reserve_joint_weight_sum {V : Type*} [Fintype V] (draw : List V → V → ℝ)
    (hNorm : ∀ history, ∑ x : V, draw history x = 1) (k : ℕ) (history : List V) :
    ∑ path ∈ reserve_draw_paths k, reserve_joint_weight draw history path = 1 := by
  induction k generalizing history with
  | zero => simp [reserve_draw_paths, reserve_joint_weight]
  | succ k ih =>
    rw [reserve_draw_paths, sum_image (fun _ _ _ _ he => reserve_cons_injective he), sum_product]
    simp only [reserve_joint_weight]
    simp_rw [← Finset.mul_sum, ih, mul_one, hNorm]

/-- The prescribed mass is exactly the sum of joint weights of paths
agreeing with the required outcomes. -/
theorem reserve_prescribed_mass_eq_path_sum {V : Type*} [Fintype V]
    (draw : List V → V → ℝ) (specification : List (Option V)) (history : List V) :
    reserve_prescribed_mass draw specification history =
      ∑ path ∈ reserve_draw_paths specification.length,
        if reserve_path_agrees specification path then reserve_joint_weight draw history path else 0 := by
  induction specification generalizing history with
  | nil => simp [reserve_draw_paths, reserve_joint_weight, reserve_prescribed_mass, reserve_path_agrees]
  | cons condition rest ih =>
    simp only [List.length_cons]
    rw [reserve_draw_paths, sum_image (fun _ _ _ _ he => reserve_cons_injective he), sum_product]
    have hFactor (x : V) :
        ∑ path ∈ reserve_draw_paths rest.length,
          (if reserve_path_agrees rest path then
            draw history x * reserve_joint_weight draw (x :: history) path else 0) =
          draw history x * reserve_prescribed_mass draw rest (x :: history) := by
      rw [ih, Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      by_cases ht : reserve_path_agrees rest t <;> simp [ht]
    cases condition with
    | none =>
      simp only [reserve_prescribed_mass, reserve_path_agrees, reserve_joint_weight]
      exact sum_congr rfl (fun x _ => (hFactor x).symm)
    | some expected =>
      simp only [reserve_prescribed_mass]
      have hCollapse (x : V) :
          ∑ path ∈ reserve_draw_paths rest.length,
              (if reserve_path_agrees (some expected :: rest) (x :: path) then
                reserve_joint_weight draw history (x :: path) else 0) =
            if x = expected then
              draw history x * reserve_prescribed_mass draw rest (x :: history) else 0 := by
        by_cases hx : x = expected
        · subst expected
          simpa [reserve_path_agrees,reserve_joint_weight] using hFactor x
        · simp [reserve_path_agrees,hx]
      simp_rw [hCollapse]
      simp

/-- At most three sampled coordinates are needed by any replacement
position, so a linear pool-size lower bound supplies a uniform constant
in the inverse power of the order. -/
theorem reserve_reciprocal_scale_bound {c n m : ℝ} {k : ℕ}
    (hc : 0 < c) (hcUpper : c ≤ 1) (hn : 0 < n) (hm : c*n ≤ m) (hk : k ≤ 3) :
    (1 / m)^k ≤ (1 / c)^3 / n^k := by
  have hm0 : 0 < m := (mul_pos hc hn).trans_le hm
  have hcPow : 1 ≤ 1 / c := by
    simpa using one_div_le_one_div_of_le hc hcUpper
  calc
    _ ≤ (1 / (c*n))^k :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (mul_pos hc hn) hm) k
    _ = (1/c)^k / n^k := by rw [← div_pow, div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ hcPow hk) (pow_nonneg hn.le k)

#print axioms reserve_pinned_input_count
#print axioms reserve_column_bound_from_inheritance
#print axioms reserve_prescribed_mass_bound
#print axioms reserve_uniform_prescribed_mass_bound
#print axioms reserve_reciprocal_scale_bound
#print axioms reserve_joint_weight_sum
#print axioms reserve_prescribed_mass_eq_path_sum

end

end DLP.PaperC
