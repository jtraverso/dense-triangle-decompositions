module

public import DeficitIdentity
public import SlackTransferLeeFamily
public import S2EqualityAverages

@[expose] public section


namespace DLP.PaperC

open Finset DLP.Structural SlackTransfer.LeeFamily
open scoped Classical

variable {V : Type} [Fintype V]

theorem color_sum_zero_iff_lee_completion (i j k : Fin 4) :
    color i + color j + color k = 0 ↔ k = leeCompletion i j := by
  revert i j k
  decide

/-- On the original host, the completion deficit equals the missing-neighborhood
overlap plus the forbidden completions outside the Lee color and the unused budget. -/
theorem physical_lee_completion_defect (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (u v : V) (M : ℕ) (hbudget : (C.missing u v).card ≤ M) :
    let K := univ.filter (fun w : V => c w = leeCompletion (c u) (c v))
    let A := K \ C.nbrs u
    let B := K \ C.nbrs v
    A.card + B.card + M = K.card + (A ∩ B).card +
      (C.missing u v \ K).card + (M - (C.missing u v).card) := by
  intro K A B
  have hK : C.common u v ∩ K ⊆ C.missing u v := by
    intro w hw
    obtain ⟨hcommon, hcolor⟩ := mem_inter.mp hw
    have hwcolor : c w = leeCompletion (c u) (c v) := (mem_filter.mp hcolor).2
    apply mem_sdiff.mpr ⟨hcommon, ?_⟩
    intro hlink
    have ht := (C.mem_link).mp hlink
    obtain ⟨huv, huw, hvw⟩ := C.tri_ne ht
    have hz := (color_sum_zero_iff_lee_completion (c u) (c v) (c w)).mpr hwcolor
    exact (show color (c u) + color (c v) + color (c w) ≠ 0 from by
      simpa [Complex.Tri, sum_insert, huv, huw, hvw, add_assoc] using hface _ ht) hz
  have hinter : C.missing u v ∩ K = C.common u v ∩ K := by
    apply Subset.antisymm
    · intro w hw
      obtain ⟨hm, hk⟩ := mem_inter.mp hw
      exact mem_inter.mpr ⟨(mem_sdiff.mp hm).1, hk⟩
    · exact subset_inter hK inter_subset_right
  have hcom : K \ (A ∪ B) = C.common u v ∩ K := by
    ext w
    change w ∈ K \ ((K \ C.nbrs u) ∪ (K \ C.nbrs v)) ↔ w ∈ C.common u v ∩ K
    simp only [mem_sdiff, mem_union, mem_inter, C.mem_nbrs, C.mem_common]
    tauto
  have hcount : (C.missing u v).card =
      (K \ (A ∪ B)).card + (C.missing u v \ K).card := by
    rw [hcom, ← hinter]
    exact (card_inter_add_card_sdiff _ _).symm
  exact completion_defect_identity K A B _ _ M sdiff_subset sdiff_subset hcount hbudget

/-- The averaged excess for an ordered pair of endpoint classes. -/
def leePairDeficit (x : Fin 4 → Fin 4 → ℚ) (c : Fin 4 → ℚ) (M : ℚ)
    (i j : Fin 4) : ℚ :=
  let k := leeCompletion i j
  x i k + x j k - (c k - M)

private theorem sum_over_lee_completion (i : Fin 4) (f : Fin 4 → ℚ) :
    (∑ j, f (leeCompletion i j)) = ∑ k, f k := by
  have hb : ∀ i, Function.Bijective (leeCompletion i) := by decide
  exact Fintype.sum_bijective (leeCompletion i) (hb i) _ f (fun _ => rfl)

/-- The ordered color-pair sum accounts for twice the column deficits. -/
theorem sum_lee_pair_deficits (x : Fin 4 → Fin 4 → ℚ) (c : Fin 4 → ℚ) (M : ℚ) :
    (∑ i, ∑ j, leePairDeficit x c M i j) =
      2 * ∑ k, ((∑ i, x i k) - 2 * (c k - M)) := by
  have hleft : (∑ i, ∑ j, x i (leeCompletion i j)) = ∑ i, ∑ k, x i k :=
    sum_congr rfl (fun i _ => sum_over_lee_completion i (x i))
  have hright : (∑ i, ∑ j, x j (leeCompletion i j)) = ∑ j, ∑ k, x j k := by
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    calc
      _ = ∑ i, x j (leeCompletion j i) :=
        sum_congr rfl (fun i _ => congrArg (x j) (leeCompletion_symm i j))
      _ = _ := sum_over_lee_completion j (x j)
  have hcent : (∑ i, ∑ j, (c (leeCompletion i j) - M)) = 4 * ∑ k, (c k - M) := by
    calc
      _ = ∑ _i : Fin 4, ∑ k, (c k - M) :=
        sum_congr rfl (fun i _ => sum_over_lee_completion i (fun k => c k - M))
      _ = _ := by
        simp [nsmul_eq_mul]
        ring
  calc
    _ = (∑ i, ∑ j, x i (leeCompletion i j)) + (∑ i, ∑ j, x j (leeCompletion i j)) -
        ∑ i : Fin 4, ∑ j : Fin 4, (c (leeCompletion i j) - M) := by
      simp only [leePairDeficit, sum_sub_distrib, sum_add_distrib]
    _ = 2 * (∑ k, ∑ i, x i k) - 4 * ∑ k, (c k - M) := by
      rw [hleft, hright, hcent, sum_comm (f := x)]
      ring
    _ = _ := by
      simp only [sum_sub_distrib, ← mul_sum]
      ring

/-- Summing the pair bounds over both orientations gives the ordered
defect bound. Each unordered edge contributes twice to this sum. -/
theorem ordered_lee_defect_le_slack
    (x z : Fin 4 → Fin 4 → ℚ) (c : Fin 4 → ℚ) (n D M cmax : ℚ)
    (hc : ∑ i, c i = n)
    (hclass : ∀ i, 0 ≤ c i ∧ c i ≤ cmax)
    (hrow : ∀ i, (∑ k, x i k) ≤ D)
    (hdef : ∀ i j, 0 ≤ leePairDeficit x c M i j)
    (hpair : ∀ i j, 2 * z i j ≤ 3 * c i * c j * leePairDeficit x c M i j) :
    (∑ i, ∑ j, z i j) ≤ 6 * cmax ^ 2 * (2 * D + 4 * M - n) := by
  have hmax : 0 ≤ cmax := (hclass 0).1.trans (hclass 0).2
  have hsingle (i j : Fin 4) : 2 * z i j ≤ 3 * cmax ^ 2 * leePairDeficit x c M i j := by
    have hprod : c i * c j ≤ cmax * cmax :=
      mul_le_mul (hclass i).2 (hclass j).2 (hclass j).1 hmax
    have hscaled := mul_le_mul_of_nonneg_right hprod (hdef i j)
    calc
      _ ≤ 3 * c i * c j * leePairDeficit x c M i j := hpair i j
      _ = 3 * ((c i * c j) * leePairDeficit x c M i j) := by ring
      _ ≤ 3 * ((cmax * cmax) * leePairDeficit x c M i j) :=
        mul_le_mul_of_nonneg_left hscaled (by norm_num)
      _ = _ := by ring
  have hsummed :
      2 * (∑ i, ∑ j, z i j) ≤
        (3 * cmax ^ 2) * (∑ i, ∑ j, leePairDeficit x c M i j) := by
    calc
      _ = ∑ i, ∑ j, 2 * z i j := by simp only [mul_sum]
      _ ≤ ∑ i, ∑ j, 3 * cmax ^ 2 * leePairDeficit x c M i j :=
        sum_le_sum (fun i _ => sum_le_sum (fun j _ => hsingle i j))
      _ = _ := by simp only [mul_sum]
  have hrows : 0 ≤ ∑ i, (D - ∑ k, x i k) :=
    sum_nonneg (fun i _ => sub_nonneg.mpr (hrow i))
  have hpairs : (∑ i, ∑ j, leePairDeficit x c M i j) ≤ 4 * (2 * D + 4 * M - n) := by
    rw [sum_lee_pair_deficits]
    linarith only [hrows, mixed_deficit_sum x c n D M hc]
  have htotal := hsummed.trans (mul_le_mul_of_nonneg_left hpairs (by positivity : 0 ≤ 3 * cmax ^ 2))
  have hrhs : (3 * cmax ^ 2) * (4 * (2 * D + 4 * M - n)) =
      2 * (6 * cmax ^ 2 * (2 * D + 4 * M - n)) := by ring
  rw [hrhs] at htotal
  linarith only [htotal]

#print axioms physical_lee_completion_defect
#print axioms sum_lee_pair_deficits
#print axioms ordered_lee_defect_le_slack

end DLP.PaperC
