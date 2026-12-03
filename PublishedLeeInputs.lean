module

public import PublishedThreshold
public import DLP.CompleteSeedSharp

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Filter Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common-link estimate used when embedding a vertex incident to at most
four previously specified triangles in Lee's rooted absorber construction. -/
theorem four_links_lower (C : Complex V) (p : Fin 4 → V × V) {ε : ℝ}
    (h : ∀ i, (3/4 + ε) * C.order ≤ ((C.link (p i).1 (p i).2).card : ℝ)) :
    4 * ε * C.order ≤
      (((C.link (p 0).1 (p 0).2 ∩ C.link (p 1).1 (p 1).2) ∩
        (C.link (p 2).1 (p 2).2 ∩ C.link (p 3).1 (p 3).2)).card : ℝ) := by
  let L (i : Fin 4) := C.link (p i).1 (p i).2
  change _ ≤ (((L 0 ∩ L 1) ∩ (L 2 ∩ L 3)).card : ℝ)
  have h₀ := card_inter_lower (L 0) (L 1)
  have h₁ := card_inter_lower (L 2) (L 3)
  have h₂ := card_inter_lower (L 0 ∩ L 1) (L 2 ∩ L 3)
  change ∀ i, (3/4 + ε) * C.order ≤ ((L i).card : ℝ) at h
  unfold Complex.order at *
  linarith [h 0, h 1, h 2, h 3]

theorem exists_common_link_outside (C : Complex V) (p : Fin 4 → V × V)
    {ε : ℝ} (h : ∀ i, (3/4 + ε) * C.order ≤ ((C.link (p i).1 (p i).2).card : ℝ))
    (used : Finset V) (hused : (used.card : ℝ) < 4 * ε * C.order) :
    ∃ x ∉ used, ∀ i, C.Tri (p i).1 (p i).2 x := by
  let Q := (C.link (p 0).1 (p 0).2 ∩ C.link (p 1).1 (p 1).2) ∩
    (C.link (p 2).1 (p 2).2 ∩ C.link (p 3).1 (p 3).2)
  have hcard : used.card < Q.card := by
    exact_mod_cast hused.trans_le (four_links_lower C p h)
  have hsub : ¬ Q ⊆ used := fun hs => (not_le_of_gt hcard) (card_le_card hs)
  obtain ⟨x, hx, hxu⟩ := not_subset.mp hsub
  change x ∈ _ ∩ _ at hx
  simp only [mem_inter, C.mem_link] at hx
  refine ⟨x, hxu, ?_⟩
  intro i
  fin_cases i
  · exact hx.1.1
  · exact hx.1.2
  · exact hx.2.1
  · exact hx.2.2

/-- The exact diffuse fractional seed needed in the complete-shadow setting of
DLP Corollary 1.6, at the `log² n / n` cap of Lee Lemma 4.1. -/
theorem diffuse_complete : ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (C : Complex V), N ≤ Fintype.card V → C.graph = ⊤ →
    (∀ u v, u ≠ v → (3/4) * C.order ≤ ((C.link u v).card : ℝ)) →
    ∃ μ : Finset V → ℝ, (∀ t, 0 ≤ μ t) ∧ (∀ t, t ∉ C.faces → μ t = 0) ∧
      (∀ t ∈ C.faces, μ t ≤ Real.log C.order ^ 2 / C.order) ∧
      ∀ u v, u ≠ v → ∑ t ∈ C.faces with u ∈ t ∧ v ∈ t, μ t = 1 := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop (19 : ℝ))
  refine ⟨max 200 N, ?_⟩
  intro V _ _ C hn hcomplete hlink
  have hn' : (200 : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_left 200 N).trans hn
  have hnpos : 0 < Fintype.card V := lt_of_lt_of_le (by decide : 0 < 200) ((le_max_left 200 N).trans hn)
  have hd : C.Dense (1/200) (1/4) := by
    constructor
    · intro v
      have hnr : C.nbrs v = univ.erase v := by
        ext x
        simp [hcomplete, ne_comm]
      have hc := card_erase_add_one (mem_univ v)
      rw [card_univ, ← hnr] at hc
      have hcv : C.degree v + 1 = C.order := by
        unfold Complex.degree Complex.order
        exact_mod_cast hc
      linarith
    · intro u v huv
      have hcard : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card := by
        exact_mod_cast C.missing_card_add_link u v
      linarith [common_card_le C huv, hlink u v huv.ne]
  obtain ⟨μ, hμ, hsupp, hb, hload⟩ := Optimized.exists_diffuse_fractional_weights C hd
    (by norm_num) (by norm_num) (show 0 < (1/20 : ℝ) by norm_num) (by norm_num) hnpos
    (by norm_num [OptimizedAnalytic.alpha, OptimizedAnalytic.beta])
  refine ⟨μ, hμ, hsupp, ?_, ?_⟩
  · intro t ht
    have hbig : 19 ≤ Real.log C.order := hN _ ((le_max_right 200 N).trans hn)
    have hsquare : (9 : ℝ) / (1/20) ≤ Real.log C.order ^ 2 := by
      nlinarith [sq_nonneg (Real.log C.order - 19)]
    exact (hb t ht).2.trans (div_le_div_of_nonneg_right hsquare C.order_nonneg)
  · intro u v huv
    apply hload
    simpa [hcomplete] using huv

end DLP.Published.Lee

#print axioms DLP.Published.Lee.four_links_lower
#print axioms DLP.Published.Lee.exists_common_link_outside
#print axioms DLP.Published.Lee.diffuse_complete
