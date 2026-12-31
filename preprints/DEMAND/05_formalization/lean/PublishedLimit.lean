module

public import PublishedThreshold
public import DLP.ComplexIncidence
public import DLP.TypedEncoding

@[expose] public section

noncomputable section
namespace DLP.Published
open Finset Classical Filter
open scoped Topology

theorem stsBound_one (ε : ℝ) : STSBound ε 1 := by
  refine ⟨3, ?_⟩
  intro V _ _ C hn _ hl
  have hn' : (3 : ℝ) ≤ C.order := by unfold Complex.order; exact_mod_cast hn
  have hpos : 0 < C.order - 2 := by linarith
  let μ : ComplexIncidence.Face C → ℝ := fun _ => 1 / (C.order - 2)
  refine ⟨ComplexIncidence.extendWeight C μ, ?_, ?_, ?_⟩
  · intro T
    unfold ComplexIncidence.extendWeight
    split_ifs
    · exact div_nonneg (by norm_num) hpos.le
    · exact le_rfl
  · intro T ht
    simp [ComplexIncidence.extendWeight, ht]
  · intro u v huv
    let row : ComplexIncidence.Edge C := ⟨(u, v), huv⟩
    have h := ComplexIncidence.load_eq_sum_faces_extend C μ row
    change _ = ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, ComplexIncidence.extendWeight C μ t at h
    rw [← h]
    change Incidence.load (ComplexIncidence.incidence C) (fun _ => 1 / (C.order - 2)) row = 1
    rw [Incidence.load_const, ComplexIncidence.degree_eq_link_card]
    have hle : ((C.link u v).card : ℝ) ≤ (C.common u v).card := by
      exact_mod_cast card_le_card (C.link_subset_common u v)
    have hcard : ((C.link u v).card : ℝ) = C.order - 2 := by
      linarith [hl u v huv, hle, common_card_le C huv]
    change ((C.link u v).card : ℝ) * (1 / (C.order - 2)) = 1
    rw [hcard, mul_one_div_cancel hpos.ne']

theorem STSBound.of_deficit_le {ε ε' c : ℝ} (hε : ε ≤ ε') (h : STSBound ε' c) : STSBound ε c := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max 1 N, ?_⟩
  intro V _ _ C hn hd hl
  have hn₁ : (1 : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_left 1 N).trans hn
  refine hN C ((le_max_right 1 N).trans hn) ?_ hl
  intro v
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hε 1) (sub_nonneg.mpr hn₁)).trans (hd v)

def fractionalSTSThreshold (ε : ℝ) : ℝ := sInf {c : ℝ | c ∈ Set.Icc 0 1 ∧ STSBound ε c}

private theorem threshold_nonempty (ε : ℝ) :
    Set.Nonempty {c : ℝ | c ∈ Set.Icc 0 1 ∧ STSBound ε c} :=
  ⟨1, ⟨⟨by norm_num, le_rfl⟩, stsBound_one ε⟩⟩

private theorem threshold_bddBelow (ε : ℝ) :
    BddBelow {c : ℝ | c ∈ Set.Icc 0 1 ∧ STSBound ε c} := ⟨0, fun _ h => h.1.1⟩

theorem fractionalSTSThreshold_mono : Monotone fractionalSTSThreshold := by
  intro ε ε' hε
  apply le_csInf (threshold_nonempty ε')
  intro c hc
  exact csInf_le (threshold_bddBelow ε) ⟨hc.1, hc.2.of_deficit_le hε⟩

private theorem envelope_bddBelow :
    BddBelow {c : ℝ | c ∈ Set.Icc 0 1 ∧ ∃ ε ∈ Set.Ioo (0 : ℝ) 1, STSBound ε c} :=
  ⟨0, fun _ h => h.1.1⟩

private theorem envelope_nonempty :
    Set.Nonempty {c : ℝ | c ∈ Set.Icc 0 1 ∧ ∃ ε ∈ Set.Ioo (0 : ℝ) 1, STSBound ε c} :=
  ⟨1, ⟨⟨by norm_num, le_rfl⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, stsBound_one _⟩⟩

/-- Equation (1) in DLP, identifying the limit with the lower envelope. -/
theorem fractionalSTSThreshold_tendsto :
    Tendsto fractionalSTSThreshold (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 fractionalSTSLowerEnvelope) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have h₀ : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) := self_mem_nhdsWithin
    have h₁ : Set.Iio (1 : ℝ) ∈ 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [h₀, h₁] with ε hpos hlt
    apply ha.trans_le
    apply le_csInf (threshold_nonempty ε)
    intro c hc
    exact csInf_le envelope_bddBelow ⟨hc.1, ε, ⟨hpos, hlt⟩, hc.2⟩
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_lt_of_csInf_lt envelope_nonempty hb
    obtain ⟨hc, ε, hε, hbound⟩ := hc
    have hnear : Set.Iio ε ∈ 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε.1)
    filter_upwards [hnear] with e he
    exact ((fractionalSTSThreshold_mono he.le).trans (csInf_le (threshold_bddBelow ε) ⟨hc, hbound⟩)).trans_lt hcb

theorem corollary_1_5_limit : ∃ θ : ℝ,
    Tendsto fractionalSTSThreshold (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 θ) ∧ θ ≤ 73 / 100 :=
  ⟨fractionalSTSLowerEnvelope, fractionalSTSThreshold_tendsto, corollary_1_5⟩

/-- The homogeneous Steiner-system conclusion of Lee's reduction, in the
normalization of DLP Corollary 1.6. -/
def IntegralSTSBound (c : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V),
    N ≤ Fintype.card V → (Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3) →
    C.graph = ⊤ →
    (∀ u v, u ≠ v → (c + ε) * C.order ≤ ((C.link u v).card : ℝ)) →
    ∃ D : Finset (Finset V), TypedTriangle.IsDecomposition (TypedEncoding.host C)
      (TypedEncoding.types C) (TypedTriangle.edges (TypedEncoding.host C)) D

/-- The application to Lee's reduction. The reduction itself is the explicit
premise, to be supplied by a proof of the homogeneous case of Lee v2, Theorem 1.6. -/
theorem corollary_1_6_of_lee
    (lee : IntegralSTSBound (max fractionalSTSLowerEnvelope (3 / 4))) :
    IntegralSTSBound (3 / 4) := by
  have h : fractionalSTSLowerEnvelope ≤ 3 / 4 := corollary_1_5.trans (by norm_num)
  simpa only [max_eq_right h] using lee

end DLP.Published

#print axioms DLP.Published.stsBound_one
#print axioms DLP.Published.fractionalSTSThreshold_tendsto
#print axioms DLP.Published.corollary_1_5_limit
#print axioms DLP.Published.corollary_1_6_of_lee
