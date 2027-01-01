module

public import R10UnorderedIncidence
public import R10LocalKL

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def faceStar (C : Complex V) (u : V) : Finset (Face C) := univ.filter (u ∈ ·.val)

/-- Modify the potentials on the edges incident with the center of a star. -/
def starPotentialShift (C : Complex V) (u : V) (δ : UnorderedEdge C → ℝ)
    (e : UnorderedEdge C) : ℝ :=
  if u ∈ e.val then δ e else 0

private theorem zero_outside_star (C : Complex V) (u : V) (e : UnorderedEdge C)
    (t : Face C) (he : u ∈ e.val) (ht : u ∉ t.val) :
    unorderedMatrix C e t = 0 := by
  have hz : e.val ∉ triEdges t.val := by
    intro hm
    rcases e with ⟨i,hi⟩
    induction i using Sym2.ind with
    | _ a b =>
      obtain ⟨ha,hb,_⟩ := mem_triEdges.mp hm
      rcases Sym2.mem_iff.mp he with h | h
      · exact ht (h ▸ ha)
      · exact ht (h ▸ hb)
  simp only [unorderedMatrix,ite_eq_right hz]

/-- R10's localized KL comparison on the actual faces through a vertex.
The exponential reference can be any shift on its incident edge potentials. -/
theorem physical_star_KL (C : Complex V) (u : V) (s m : Face C → ℝ)
    (δ : UnorderedEdge C → ℝ) (hs : ∀ t, 0 < s t) (hm : ∀ t, 0 < m t)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*s t =
      ∑ t, unorderedMatrix C e t*m t) :
    let q := fun t => m t*Real.exp (∑ e, unorderedMatrix C e t*starPotentialShift C u δ e)
    (∑ t ∈ faceStar C u, generalizedKL (s t) (m t)) ≤
      ∑ t ∈ faceStar C u, generalizedKL (s t) (q t) := by
  dsimp only
  let shift := starPotentialShift C u δ
  let q := fun t => m t*Real.exp (∑ e, unorderedMatrix C e t*shift e)
  have hq (t) : 0 < q t := mul_pos (hm t) (Real.exp_pos _)
  have hlog (t) : Real.log (q t/m t) = ∑ e, unorderedMatrix C e t*shift e := by
    have h : q t/m t = Real.exp (∑ e, unorderedMatrix C e t*shift e) := by
      dsimp only [q]
      rw [mul_comm]
      exact mul_div_cancel_right₀ _ (hm t).ne'
    rw [h,Real.log_exp]
  have hKL := generalizedKL_le_of_potential_shift (unorderedMatrix C) s m q shift
    hs hm hq hlog hload
  have hsame (t) (ht : t ∉ faceStar C u) : q t = m t := by
    have hn : u ∉ t.val := fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hz : (∑ e, unorderedMatrix C e t*shift e) = 0 := by
      apply sum_eq_zero
      intro e _
      by_cases he : u ∈ e.val
      · rw [zero_outside_star C u e t he hn,zero_mul]
      · simp [shift,starPotentialShift,he]
    dsimp only [q]
    rw [hz,Real.exp_zero,mul_one]
  let S := faceStar C u
  let N := univ \ S
  have hd : Disjoint S N := disjoint_sdiff
  have hsu : S ∪ N = univ := union_sdiff_of_subset (subset_univ _)
  have htail : ∑ t ∈ N, generalizedKL (s t) (q t) =
      ∑ t ∈ N, generalizedKL (s t) (m t) := by
    apply sum_congr rfl
    intro t ht
    rw [hsame t (mem_sdiff.mp ht).2]
  rw [← hsu] at hKL
  simp only [sum_union hd,htail] at hKL
  exact (add_le_add_iff_right _).mp hKL

end
end DLP.R10

#print axioms DLP.R10.physical_star_KL
