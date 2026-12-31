module

public import DLP.LocalCounts

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Dense link inversion in ordered incidence coordinates. Each physical
edge appears twice on the right. The ambient order may exceed the number
of vertices of the link. -/
theorem dense_link_inversion (G : SimpleGraph V) [DecidableRel G.Adj]
    (label : V → ℝ) {n : ℝ} (hn : 0 < n) (hsize : (Fintype.card V : ℝ) ≤ n)
    (hdegree : ∀ v, (11/20 : ℝ)*n ≤ ((G.neighborFinset v).card : ℝ)) :
    (∑ v, |label v|) ≤ (30/n) *
      ∑ v, ∑ w ∈ G.neighborFinset v, |label v+label w| := by
  let g (v : V) := ∑ w ∈ G.neighborFinset v, |label v+label w|
  let A := ∑ v, g v
  have hg (v) : 0 ≤ g v := sum_nonneg (fun _ _ => abs_nonneg _)
  have hA : 0 ≤ A := sum_nonneg (fun v _ => hg v)
  have hpair (v w : V) :
      (n/10)*(2*|label v|) ≤ (n/10)*|label v+label w|+g v+g w := by
    let I := G.neighborFinset v ∩ G.neighborFinset w
    have hI : n/10 ≤ (I.card : ℝ) := by
      have h := card_inter_lower (G.neighborFinset v) (G.neighborFinset w)
      change ((G.neighborFinset v).card : ℝ) + (G.neighborFinset w).card -
        Fintype.card V ≤ (I.card : ℝ) at h
      linarith [hdegree v,hdegree w]
    have htriangle (z : V) :
        2*|label v| ≤ |label v+label w|+|label v+label z|+|label w+label z| := by
      calc
        _ = |(label v+label w)+(label v+label z)-(label w+label z)| := by
          rw [show (label v+label w)+(label v+label z)-(label w+label z) =
            2*label v by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ |(label v+label w)+(label v+label z)|+|label w+label z| := by
          rw [sub_eq_add_neg]
          simpa only [abs_neg] using
            (abs_add_le ((label v+label w)+(label v+label z)) (-(label w+label z)))
        _ ≤ _ := add_le_add_left
          (abs_add_le (label v+label w) (label v+label z)) |label w+label z|
    have hisum := sum_le_sum (s := I) (fun z _ => htriangle z)
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hisum
    have h₁ : ∑ z ∈ I, |label v+label z| ≤ g v :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => abs_nonneg _)
    have h₂ : ∑ z ∈ I, |label w+label z| ≤ g w :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _)
    by_cases hpos : 0 ≤ 2*|label v|-|label v+label w|
    · have hc := mul_le_mul_of_nonneg_right hI hpos
      nlinarith only [hc,hisum,h₁,h₂]
    · have hc := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n/10 by positivity)
        (le_of_not_ge hpos)
      nlinarith only [hc,hg v,hg w]
  have hvertex (v : V) : (11/100 : ℝ)*n^2*|label v| ≤
      (11/10 : ℝ)*n*g v+A := by
    have hw := sum_le_sum (s := G.neighborFinset v) (fun w _ => hpair v w)
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hw
    have hs : ∑ w ∈ G.neighborFinset v, g w ≤ A :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => hg w)
    have hcard : ((G.neighborFinset v).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast card_le_univ (G.neighborFinset v)
    have hv := hcard.trans hsize
    have hlow := mul_le_mul_of_nonneg_right (hdegree v)
      (show 0 ≤ (n/10)*(2*|label v|) by positivity)
    have hhigh := mul_le_mul_of_nonneg_right hv (hg v)
    change _ ≤ (n/10)*g v + ((G.neighborFinset v).card : ℝ)*g v + _ at hw
    nlinarith only [hw,hs,hlow,hhigh]
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun v _ => hvertex v)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hcap := mul_le_mul_of_nonneg_right hsize hA
  change (∑ v, |label v|) ≤ (30/n)*A
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hn).mpr
  apply (mul_le_mul_iff_of_pos_right hn).mp
  have hnonneg := mul_nonneg hn.le hA
  change (11/100 : ℝ)*n^2*(∑ v, |label v|) ≤ _ at hsum
  nlinarith only [hsum,hcap,hnonneg]

end DLP.R10

#print axioms DLP.R10.dense_link_inversion
