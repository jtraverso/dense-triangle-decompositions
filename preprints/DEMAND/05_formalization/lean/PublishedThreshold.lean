module

public import PublishedDLP

@[expose] public section

noncomputable section
namespace DLP.Published
open Finset Classical

/-- The eventual fractional-decomposition domain of Definition 1.2. -/
def InDomain (d₁ d₂ : ℝ) : Prop :=
  d₁ ∈ Set.Ioc 0 1 ∧ d₂ ∈ Set.Icc 0 1 ∧
  ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V),
    N ≤ Fintype.card V → C.Dense d₁ d₂ → Fractional C

theorem theorem_1_4_domain {d₁ d₂ : ℝ} (h₁ : d₁ ∈ Set.Ioc 0 1) (h₂ : d₂ ∈ Set.Icc 0 1)
    (h : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1) : InDomain d₁ d₂ := by
  refine ⟨h₁, h₂, 0, ?_⟩
  intro V _ _ C _ hd
  exact exists_fractional_weights C hd h₁.1.le h₂.1 h

theorem common_card_le {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)
    {u v : V} (huv : C.graph.Adj u v) : ((C.common u v).card : ℝ) ≤ C.order - 2 := by
  let roots : Finset V := {u, v}
  have hroots : roots.card = 2 := by simp [roots, huv.ne]
  have hsub : C.common u v ⊆ univ \ roots := by
    intro x hx
    obtain ⟨hu, hv⟩ := C.mem_common.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _, by simpa [roots] using And.intro hu.ne.symm hv.ne.symm⟩
  have hcount := card_sdiff_add_card_eq_card (subset_univ roots)
  rw [hroots, card_univ] at hcount
  have hn : (C.common u v).card + 2 ≤ Fintype.card V := by
    have := card_le_card hsub
    omega
  unfold Complex.order
  have hn' : ((C.common u v).card : ℝ) + 2 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  linarith

/-- Corollary 1.5 with its finite, uniformly quantified shadow and link bounds. -/
theorem corollary_1_5_finite {ε t : ℝ} (hε : 0 ≤ ε) (he : ε < t) (ht : t ≤ 21 / 100) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V),
      N ≤ Fintype.card V →
      (∀ v, (1 - ε) * (C.order - 1) ≤ C.degree v) →
      (∀ u v, C.graph.Adj u v →
        (73 / 100 + (9 / 7) * t) * (C.order - 2) ≤ ((C.link u v).card : ℝ)) → Fractional C := by
  let d₂ : ℝ := 27 / 100 - (9 / 7) * t
  have h₂ : 0 ≤ d₂ := by dsimp [d₂]; linarith
  have htpos : 0 < t := hε.trans_lt he
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (t - ε))
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro V _ _ C hn hdeg hlink
  have hn' : (N : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_right 2 N).trans hn
  have hg : 1 ≤ C.order * (t - ε) :=
    (div_le_iff₀ (sub_pos.mpr he)).mp (hN.trans hn')
  have hd : C.Dense t d₂ := by
    constructor
    · intro v
      linarith [hdeg v]
    · intro u v huv
      have hcard : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card := by
        exact_mod_cast C.missing_card_add_link u v
      have hc := common_card_le C huv
      have hl := hlink u v huv
      dsimp [d₂] at h₂ ⊢
      linarith
  exact exists_fractional_weights C hd htpos.le h₂ (by dsimp [d₂]; linarith)

/-- Threshold guarantee in the near-complete-shadow regime of the paper. -/
def STSBound (ε c : ℝ) : Prop :=
  ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Complex V),
    N ≤ Fintype.card V →
    (∀ v, (1 - ε) * (C.order - 1) ≤ C.degree v) →
    (∀ u v, C.graph.Adj u v → c * (C.order - 2) ≤ ((C.link u v).card : ℝ)) → Fractional C

theorem corollary_1_5_bound {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, ε ∈ Set.Ioo 0 1 ∧ STSBound ε (73 / 100 + η) := by
  let t : ℝ := min (21 / 200) ((7 / 18) * η)
  have htpos : 0 < t := lt_min (by norm_num) (by positivity)
  have htmax : t ≤ 21 / 200 := min_le_left _ _
  have htη : t ≤ (7 / 18) * η := min_le_right _ _
  obtain ⟨N, hN, hN'⟩ := corollary_1_5_finite (ε := t / 2) (t := t)
    (by positivity) (by linarith) (by linarith)
  refine ⟨t / 2, ⟨by positivity, by linarith⟩, N, ?_⟩
  intro V _ _ C hn hd hl
  have hn₂ : (2 : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast hN.trans hn
  apply hN' C hn hd
  intro u v huv
  exact (mul_le_mul_of_nonneg_right (by linarith : 73 / 100 + 9 / 7 * t ≤ 73 / 100 + η)
    (sub_nonneg.mpr hn₂)).trans (hl u v huv)

/-- The lower envelope over positive shadow deficits, corresponding to the
right limit of the monotone fractional STS threshold. -/
def fractionalSTSLowerEnvelope : ℝ :=
  sInf {c : ℝ | c ∈ Set.Icc 0 1 ∧ ∃ ε ∈ Set.Ioo (0 : ℝ) 1, STSBound ε c}

theorem corollary_1_5 : fractionalSTSLowerEnvelope ≤ 73 / 100 := by
  by_contra h
  let η := min ((fractionalSTSLowerEnvelope - 73 / 100) / 2) (27 / 200 : ℝ)
  have hη : 0 < η := lt_min (by linarith [lt_of_not_ge h]) (by norm_num)
  have hη₀ : η ≤ (fractionalSTSLowerEnvelope - 73 / 100) / 2 := min_le_left _ _
  have hη₁ : η ≤ 27 / 200 := min_le_right _ _
  obtain ⟨ε, hε, hb⟩ := corollary_1_5_bound hη
  have hc : (73 / 100 + η : ℝ) ∈
      {c : ℝ | c ∈ Set.Icc 0 1 ∧ ∃ ε ∈ Set.Ioo (0 : ℝ) 1, STSBound ε c} :=
    ⟨⟨by linarith, by linarith⟩, ε, hε, hb⟩
  have hlo : BddBelow {c : ℝ | c ∈ Set.Icc 0 1 ∧ ∃ ε ∈ Set.Ioo (0 : ℝ) 1, STSBound ε c} :=
    ⟨0, fun c hc => hc.1.1⟩
  have hu : fractionalSTSLowerEnvelope ≤ 73 / 100 + η := csInf_le hlo hc
  linarith

end DLP.Published

#print axioms DLP.Published.theorem_1_4_domain
#print axioms DLP.Published.corollary_1_5_finite
#print axioms DLP.Published.corollary_1_5_bound
#print axioms DLP.Published.corollary_1_5
