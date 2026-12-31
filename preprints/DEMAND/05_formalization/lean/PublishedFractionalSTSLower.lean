module

public import PublishedShadow
public import PublishedTripartite

@[expose] public section

/-! The lower bound on the fractional Steiner triple system threshold in
DLP §1.2, derived from Proposition 4.2 in the actual-shadow formulation. -/

noncomputable section
namespace DLP.Published
open Finset Filter Classical
open scoped Topology

theorem not_stsShadowBound_below_two_thirds {ε c : ℝ} (he : 0 ≤ ε)
    (hc : c < 2/3) : ¬ STSShadowBound ε c := by
  rintro ⟨N, hN⟩
  let g : ℝ := 2/3-c
  have hg : 0 < g := sub_pos.mpr hc
  obtain ⟨k, hk⟩ := exists_nat_gt ((8/3 : ℝ)/g)
  let m := N+k+5
  let a : Fin 3 → ℕ := fun _ => m
  let C := Tripartite.complex a
  have hn : Fintype.card (Tripartite.Vertex a) = 3*m := by
    rw [Fintype.card_sigma]
    simp [a]
  have ho : C.order = (3 : ℝ)*m := by
    unfold Complex.order
    exact_mod_cast hn
  have h5 : 5 ≤ Fintype.card (Tripartite.Vertex a) := by rw [hn]; dsimp [m]; omega
  have hN' : N ≤ Fintype.card (Tripartite.Vertex a) := by rw [hn]; dsimp [m]; omega
  have h5' : (5 : ℝ) ≤ C.order := by unfold Complex.order; exact_mod_cast h5
  obtain ⟨hno, hlink⟩ := Tripartite.proposition_4_2 a (by intro i j; simp [a]) h5
  have htop : C.graph = ⊤ := rfl
  have hdegree (v : Tripartite.Vertex a) : C.degree v = C.order-1 := by
    have h : C.nbrs v = univ.erase v := by
      ext w
      simp [htop, ne_comm]
    rw [Complex.degree, h, card_erase_of_mem (mem_univ v), card_univ,
      Nat.cast_sub, Nat.cast_one]
    · rfl
    · omega
  have hk' : (k : ℝ) ≤ C.order-2 := by
    have h : k+2 ≤ 3*m := by dsimp [m]; omega
    have hr : (k : ℝ)+2 ≤ 3*(m : ℝ) := by exact_mod_cast h
    linarith
  have hgap : (8/3 : ℝ) < g*(C.order-2) := by
    rw [div_lt_iff₀ hg] at hk
    exact hk.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hk' hg.le)
  apply hno
  refine hN C hN' ?_ ?_ ?_
  · intro u v huv
    apply card_pos.mp
    have hh := hlink u v huv.ne
    have hp : (0 : ℝ) < (C.link u v).card := by linarith
    exact_mod_cast hp
  · intro v
    rw [hdegree]
    nlinarith [mul_nonneg he (show 0 ≤ C.order-1 by linarith)]
  · intro u v huv
    have hh := hlink u v huv.ne
    dsimp [g] at hgap
    nlinarith

/-- Every nonnegative shadow deficit has threshold at least two thirds. -/
theorem fractionalSTSThreshold_ge_two_thirds {ε : ℝ} (he : 0 ≤ ε) :
    2/3 ≤ fractionalSTSThreshold ε := by
  rw [fractionalSTSThreshold_eq_shadow]
  apply le_csInf
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, (stsBound_iff_shadow (by norm_num)).mp (stsBound_one ε)⟩
  · rintro c ⟨_, h⟩
    exact le_of_not_gt fun hc => not_stsShadowBound_below_two_thirds he hc h

/-- The bound also holds at the right limit defining the fractional threshold. -/
theorem fractional_sts_right_limit_ge_two_thirds :
    2/3 ≤ fractionalSTSLowerEnvelope := by
  let : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
  apply ge_of_tendsto fractionalSTSThreshold_tendsto
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε he
  exact fractionalSTSThreshold_ge_two_thirds (Set.mem_Ioi.mp he).le

theorem fractional_sts_right_limit_bounds :
    Tendsto fractionalSTSThreshold (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 fractionalSTSLowerEnvelope) ∧
    2/3 ≤ fractionalSTSLowerEnvelope ∧ fractionalSTSLowerEnvelope ≤ 73/100 :=
  ⟨fractionalSTSThreshold_tendsto, fractional_sts_right_limit_ge_two_thirds, corollary_1_5⟩

end DLP.Published

#print axioms DLP.Published.fractional_sts_right_limit_bounds

