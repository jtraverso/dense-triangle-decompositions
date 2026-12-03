module

public import SlackTransferRepair

@[expose] public section

open Finset
open scoped Classical BigOperators

namespace DLP.PaperC.SlackTransfer

/-- A root edge contributes to the incident counts of its two endpoints. -/
theorem twice_card_le_order_mul_degree {V : Type*} [Fintype V]
    (F : Finset (Sym2 V)) (u v : Sym2 V → V) {D : ℕ}
    (hlabel : ∀ e ∈ F, s(u e, v e) = e) (hne : ∀ e ∈ F, u e ≠ v e)
    (hdeg : ∀ a, (incident F a).card ≤ D) :
    2 * F.card ≤ Fintype.card V * D := by
  have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset V)) (t := F) (r := fun a e => a ∈ e)
  simp only [bipartiteAbove, bipartiteBelow] at hsum
  have hendpoints (e : Sym2 V) (he : e ∈ F) :
      ((univ : Finset V).filter (fun x => x ∈ e)).card = 2 := by
    rw [← hlabel e he]
    have hset : (univ : Finset V).filter (fun x => x ∈ s(u e, v e)) = {u e, v e} := by
      ext x
      simp [Sym2.mem_iff]
    rw [hset, card_pair (hne e he)]
  calc
    _ = ∑ e ∈ F, ((univ : Finset V).filter (fun x => x ∈ e)).card := by
      rw [sum_congr rfl hendpoints]
      simp [mul_comm]
    _ = ∑ x : V, (incident F x).card := hsum.symm
    _ ≤ ∑ _x : V, D := sum_le_sum (fun x _ => hdeg x)
    _ = _ := by simp

/-- The floor cap used in the written proof meets the integer exclusion
budget and the claimed maximum degree bound. -/
theorem repair_floor_budget (n m D K : ℕ) (ε κ : ℝ) (hε : 0 < ε)
    (hεle : ε ≤ 1) (hκ : 7 * ε < κ) (hlarge : 2 ≤ ε * n)
    (hcount : 2 * m ≤ n * D) (hD : (D : ℝ) ≤ ε^2 * n) (hK : κ * n ≤ K) :
    let T := ⌊ε * n⌋₊
    0 < T ∧ m / T + 2 * D + 4 * T < K ∧
      ((2 * D + 2 * T : ℕ) : ℝ) ≤ 2 * (ε^2 + ε) * n := by
  let T := ⌊ε * n⌋₊
  have hn : 0 < (n : ℝ) := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos hε.le hn
    linarith
  have hT₁ : (T : ℝ) ≤ ε * n := Nat.floor_le (by positivity)
  have hT₂ : ε * n / 2 ≤ (T : ℝ) := by
    have hlt : ε * n < (T : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hT : 0 < (T : ℝ) := by linarith
  have hcountR : 2 * (m : ℝ) ≤ (n : ℝ) * D := by exact_mod_cast hcount
  have hfill : (m : ℝ) ≤ (ε * n) * T := by
    calc
      (m : ℝ) ≤ (n : ℝ) * D / 2 := by linarith
      _ ≤ (n : ℝ) * (ε^2 * n) / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD hn.le) (by norm_num)
      _ = (ε * n) * (ε * n / 2) := by ring
      _ ≤ (ε * n) * T := mul_le_mul_of_nonneg_left hT₂ (by positivity)
  have hquot : ((m / T : ℕ) : ℝ) ≤ ε * n := by
    have hmul : ((m / T : ℕ) : ℝ) * T ≤ m := by exact_mod_cast Nat.div_mul_le_self m T
    exact le_of_mul_le_mul_right (hmul.trans hfill) hT
  have hεsq : ε^2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hεle)]
  have hDR := hD.trans (mul_le_mul_of_nonneg_right hεsq hn.le)
  have hstrict : (7 * ε) * (n : ℝ) < κ * n := mul_lt_mul_of_pos_right hκ hn
  refine ⟨by exact_mod_cast hT, ?_, ?_⟩
  · have h : ((m / T : ℕ) : ℝ) + 2 * D + 4 * T < K := by linarith
    exact_mod_cast h
  · push_cast
    linarith

#print axioms twice_card_le_order_mul_degree
#print axioms repair_floor_budget

end DLP.PaperC.SlackTransfer
