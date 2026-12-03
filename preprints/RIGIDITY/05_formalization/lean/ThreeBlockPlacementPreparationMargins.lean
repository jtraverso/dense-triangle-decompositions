import ThreeBlockPlacementCurrentHoles

namespace DLP.PaperC

/-- Choose explicit positive margins for the current-pair preparation.
The bound applies to every pair and every group size above the same
minimum. -/
theorem placement_group_preparation_margins (q : ℕ) (hq : 0 < q) {δ K : ℝ}
    (hδ : 0 < δ) :
    ∃ α ℓ m₀ : ℝ, 0 < α ∧ α ≤ 1/2 ∧ 0 < ℓ ∧ 0 < m₀ ∧
      ∀ m ≥ m₀, ∀ τ ≤ ℓ,
        α+q*τ+q*K/m ≤ δ ∧
        2*α+(2*(q : ℝ)+2)*τ+2*q/(16*(q : ℝ)+1)+
          (K*(2+4*q)+(2*(q : ℝ)+2)*(2*K+K^2)+2+2*K)/m < 1 := by
  let q' := (q : ℝ)
  let A := K*(2+4*q')+(2*q'+2)*(2*K+K^2)+2+2*K
  let α := min (δ/4) (1/16)
  let ℓ := min (δ/(4*q')) (1/(8*(2*q'+2)))
  let m₀ := max 1 (max (4*q'*K/δ) (8*A))
  let Bₛ := 16*q'+1
  have hq' : 0 < q' := Nat.cast_pos.mpr hq
  have hα : 0 < α := lt_min (by positivity) (by norm_num)
  have hαδ : α ≤ δ/4 := min_le_left _ _
  have hα16 : α ≤ 1/16 := min_le_right _ _
  have hℓ : 0 < ℓ := lt_min (by positivity) (by positivity)
  have hm₀ : 0 < m₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hBₛ : 1 ≤ Bₛ := by dsimp [Bₛ]; linarith
  refine ⟨α,ℓ,m₀,hα,by linarith only [hα16],hℓ,hm₀,?_⟩
  intro m hm τ hτ
  have hm' := hm₀.trans_le hm
  have hqτ : q'*τ ≤ δ/4 := by
    have h := (le_div_iff₀ (show 0 < 4*q' by positivity)).mp (hτ.trans (min_le_left _ _))
    nlinarith only [h]
  have hQτ : (2*q'+2)*τ ≤ 1/8 := by
    have h := (le_div_iff₀ (show 0 < 8*(2*q'+2) by positivity)).mp (hτ.trans (min_le_right _ _))
    nlinarith only [h]
  have hK' : q'*K/m ≤ δ/4 := by
    have h₀ : 4*q'*K/δ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
    have h := (div_le_iff₀ hδ).mp h₀
    apply (div_le_iff₀ hm').mpr
    nlinarith only [h]
  have hA' : A/m ≤ 1/8 := by
    have h : 8*A ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
    apply (div_le_iff₀ hm').mpr
    linarith only [h]
  have hB' : 2*q'/Bₛ ≤ 1/8 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hBₛ)).mpr
    dsimp [Bₛ]
    linarith
  change α+q'*τ+q'*K/m ≤ δ ∧ 2*α+(2*q'+2)*τ+2*q'/Bₛ+A/m < 1
  exact ⟨by linarith only [hαδ,hqτ,hK',hδ],by linarith only [hα16,hQτ,hB',hA']⟩

#print axioms placement_group_preparation_margins

end DLP.PaperC
