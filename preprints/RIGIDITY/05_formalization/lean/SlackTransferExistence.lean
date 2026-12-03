import SlackTransferCompletion

namespace DLP.PaperC.SlackTransfer

open DLP Finset SimpleGraph TypedTriangle DLP.Round11 DLP.Round15
open Classical

noncomputable section

variable {V : Type} [Fintype V]

/-- Restrict the coordinates of the reference representative to its skeleton. -/
def referenceCoordinates (G : SimpleGraph V) (p : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4) :
    (↥G.edgeFinset → ℤ) →ₗ[ℤ] ZMod 4 where
  toFun x := p (edgeExtension G x)
  map_add' x y := by
    have h : edgeExtension G (x + y) = edgeExtension G x + edgeExtension G y := by
      funext e
      by_cases he : e ∈ G.edgeFinset <;> simp [edgeExtension, he]
    rw [h, map_add]
  map_smul' k x := by
    have h : edgeExtension G (k • x) = k • edgeExtension G x := by
      funext e
      by_cases he : e ∈ G.edgeFinset <;> simp [edgeExtension, he]
    rw [h, map_smul]
    rfl

private theorem referenceCoordinates_apply (G : SimpleGraph V)
    (p : (Sym2 V → ℤ) →ₗ[ℤ] ZMod 4) (x : Sym2 V → ℤ)
    (hx : ∀ a ∉ G.edgeFinset, x a = 0) :
    referenceCoordinates G p (fun a => x a.val) = p x := by
  change p (edgeExtension G (fun a => x a.val)) = p x
  congr 1
  funext a
  by_cases ha : a ∈ G.edgeFinset
  · simp [edgeExtension, ha]
  · simp [edgeExtension, ha, hx a ha]

/-- The uniform degree losses in the local transfer fit within one
quarter of the original skeleton slack. -/
theorem reference_degree_budget (C H : Complex V) (u v z : Sym2 V → V)
    {D Dminus T : ℕ} (x : V) {ε σ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hεσ : ε ≤ OptimizedAnalytic.alpha * σ / 100)
    (hD : (D : ℝ) ≤ ε^2 * C.order) (hDminus : (Dminus : ℝ) ≤ ε^2 * C.order)
    (hT : (T : ℝ) ≤ ε * C.order)
    (hlabel : ∀ e ∈ exceptionalEdges C H, s(u e, v e) = e)
    (hd : (incident (exceptionalEdges C H) x).card ≤ D)
    (hdminus : (incident (C.graph.edgeFinset \ H.graph.edgeFinset) x).card ≤ Dminus)
    (hcap : ((exceptionalEdges C H).filter (fun e => z e = x)).card ≤ T) :
    ((incident (deletedReferenceEdges C H (usedSides (exceptionalEdges C H) u v z)) x).card : ℝ) ≤
      (OptimizedAnalytic.alpha * σ / 4) * C.order := by
  have hn := C.order_nonneg
  have hεsq : ε^2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  have hb := mul_le_mul_of_nonneg_right hεsq hn
  have hscale : 4 * ε ≤ OptimizedAnalytic.alpha * σ / 4 := by linarith
  calc
    _ ≤ (Dminus : ℝ) + D + 2 * T := by
      exact_mod_cast reference_deletion_incident_le C H u v z x hlabel hd hdminus hcap
    _ ≤ (4 * ε) * C.order := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale hn

/-- Two charge classes on the distinguished edge give a decomposition of the
edited target under the finite packing and residual density budgets. -/
theorem transfer_with_two_charges (σ : ℝ) (hσ : 0 < σ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C H : Complex (Fin n)) {d₁ d₂ : ℝ}, N ≤ n →
      C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
      d₁ / OptimizedAnalytic.alpha + d₂ / OptimizedAnalytic.beta ≤ 1 - σ →
      (∀ u v, s(u, v) ∈ commonEdges C H →
        ((commonFaceLoss C H u v).card : ℝ) ≤ (OptimizedAnalytic.beta * σ / 4) * C.order) →
      OrdinaryArithmetic H.graph (ind H.graph.edgeFinset) →
      ∀ (u v : Sym2 (Fin n) → Fin n) (candidate : Sym2 (Fin n) → Finset (Fin n)) (D Dminus T K : ℕ),
        0 < T →
        (∀ e ∈ exceptionalEdges C H, s(u e, v e) = e) →
        (∀ e ∈ exceptionalEdges C H, u e ≠ v e) →
        (∀ a, (incident (exceptionalEdges C H) a).card ≤ D) →
        (∀ a, (incident (C.graph.edgeFinset \ H.graph.edgeFinset) a).card ≤ Dminus) →
        (exceptionalEdges C H).card / T + 2 * D + 4 * T < K →
        ((Dminus : ℝ) + D + 2 * T) ≤ (OptimizedAnalytic.alpha * σ / 4) * C.order →
        (∀ e ∈ exceptionalEdges C H, K ≤ (candidate e).card) →
        (∀ e ∈ exceptionalEdges C H, ∀ w ∈ candidate e, w ≠ u e ∧ w ≠ v e ∧
          reserveSides (u e) (v e) w ⊆ commonEdges C H ∧ ({u e, v e, w} : Finset (Fin n)) ∈ H.faces) →
        ∀ p : (Sym2 (Fin n) → ℤ) →ₗ[ℤ] ZMod 4,
          (∀ T ∈ C.faces, p (ind (triEdges T)) = 0) →
          (∀ x, OrdinaryArithmetic C.graph x → p x = 0 ∨ p x = 2) →
          (∃ u v, C.graph.Adj u v ∧ (6 : ℤ) • p (Trades.edgeVector u v) ≠ 0) →
          ∀ f ∈ exceptionalEdges C H, ∀ r₀ r₁ : ZMod 4, r₁ - r₀ = 2 →
            (K ≤ ((candidate f).filter (fun w =>
              p (Trades.edgeVector (u f) w) + p (Trades.edgeVector (v f) w) = r₀)).card) →
            (K ≤ ((candidate f).filter (fun w =>
              p (Trades.edgeVector (u f) w) + p (Trades.edgeVector (v f) w) = r₁)).card) →
            ∃ D, IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
              (edges (TypedEncoding.host H)) D := by
  obtain ⟨N, hN⟩ := fixed_repair_completion σ hσ
  refine ⟨max N 1, ?_⟩
  intro n C H d₁ d₂ hn hd hd₁ hd₂ hreg hF hArith u v cand D Dminus T K hT
    hlabel hne hD hDminus hbudget hdegree hcand hgeom p hzero heven hodd f hf r₀ r₁ hr h₀ h₁
  have hn₁ : 1 ≤ n := (Nat.le_max_right N 1).trans hn
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hinst : instDecidableEqFin n = (fun a b => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hinst] at hDminus hgeom
  letI hDec : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  let J := commonEdges C H
  let F := exceptionalEdges C H
  let p₀ := referenceCoordinates C.graph p
  have hJ₀ : J ⊆ C.graph.edgeFinset := inter_subset_left
  have hfull : OrdinaryArithmetic (TypedEncoding.host H).G (ind (J ∪ F)) := by
    rw [show J ∪ F = H.graph.edgeFinset from common_union_exceptional C H]
    exact hArith
  have heven₀ (x : Sym2 (Fin n) → ℤ) (hx : OrdinaryArithmetic C.graph x) :
      p₀ (fun a => x a.val) = 0 ∨ p₀ (fun a => x a.val) = 2 := by
    dsimp only [p₀]
    rw [referenceCoordinates_apply C.graph p x (fun a ha => hx.1 a (fun he => ha (mem_edgeFinset.mpr he)))]
    exact heven _ hx
  have allowed (e : Sym2 (Fin n)) (he : e ∈ F) (w : Fin n) (hw : w ∈ cand e) :
      w ≠ u e ∧ w ≠ v e ∧ reserveSides (u e) (v e) w ⊆ J ∧
        IsAllowed (TypedEncoding.host H) (TypedEncoding.types H) ({u e, v e, w} : Finset (Fin n)) := by
    obtain ⟨hu, hv, hs, ht⟩ := hgeom e he w hw
    exact ⟨hu, hv, hs, (TypedEncoding.isAllowed_iff H _).mpr ht⟩
  have hweight (a b : Fin n) (hab : s(a, b) ∈ J) :
      modFourEdgeWeight C.graph p₀ s(a, b) = p (Trades.edgeVector a b) := by
    unfold modFourEdgeWeight
    apply referenceCoordinates_apply C.graph p (Trades.edgeVector a b)
    intro e he
    unfold Trades.edgeVector ind
    apply ite_eq_right
    intro hm
    have hm' : e = s(a, b) := mem_singleton.mp hm
    exact he (hm'.symm ▸ hJ₀ hab)
  have hcharge (r : ZMod 4) (hc : K ≤ ((cand f).filter (fun w =>
      p (Trades.edgeVector (u f) w) + p (Trades.edgeVector (v f) w) = r)).card) :
      K ≤ ((cand f).filter (fun w =>
        modFourEdgeWeight C.graph p₀ s(u f, w) + modFourEdgeWeight C.graph p₀ s(v f, w) = r)).card := by
    have heq : (cand f).filter (fun w =>
        modFourEdgeWeight C.graph p₀ s(u f, w) + modFourEdgeWeight C.graph p₀ s(v f, w) = r) =
        (cand f).filter (fun w =>
          p (Trades.edgeVector (u f) w) + p (Trades.edgeVector (v f) w) = r) := by
      apply filter_congr
      intro w hw
      have hsub := (allowed f hf w hw).2.2.1
      rw [hweight (u f) w (hsub (by simp [reserveSides])),
        hweight (v f) w (hsub (by simp [reserveSides]))]
    exact heq.symm ▸ hc
  obtain ⟨z, hz, hQ, hz₀⟩ := physical_repair_with_zero_character
    (TypedEncoding.host H) (TypedEncoding.types H) C.graph J F
    (common_disjoint_exceptional C H) hJ₀ u v cand hT hlabel hne hD hbudget hcand allowed
    hfull p₀ heven₀ hf r₀ r₁ hr (hcharge r₀ h₀) (hcharge r₁ h₁)
  let U := usedSides F u v z
  have hU : U ⊆ J := by
    intro e he
    obtain ⟨g, hg, heg⟩ := mem_biUnion.mp he
    exact (allowed g hg (z g) (hz.eligible g hg)).2.2.1 heg
  have hE (a : Fin n) : ((incident (deletedReferenceEdges C H U) a).card : ℝ) ≤
      (OptimizedAnalytic.alpha * σ / 4) * C.order := by
    have hb : ((incident (deletedReferenceEdges C H U) a).card : ℝ) ≤ (Dminus : ℝ) + D + 2 * T := by
      exact_mod_cast reference_deletion_incident_le C H u v z a hlabel
        (hD a) (hDminus a) (hz.apexCap a)
    exact hb.trans hdegree
  have hz' : p (ind (J \ U)) = 0 := by
    rw [← hz₀]
    symm
    apply referenceCoordinates_apply C.graph p (ind (J \ U))
    intro e he
    exact ite_eq_right fun hm => he (hJ₀ (mem_sdiff.mp hm).1)
  have hQ' := hQ
  rw [← hinst] at hQ'
  obtain ⟨Q, _, hDfull⟩ := (hN n C H U _ ((Nat.le_max_left N 1).trans hn)
    hd hd₁ hd₂ hreg hE hF hU hQ' hArith p hzero
    (fun _ ht => heven _ (clique_vector_arithmetic ht)) hodd).mpr (Or.inl (by
      have hz'' := hz'
      have hdecEq : hDec = instDecidableEqFin n := Subsingleton.elim _ _
      rw [hdecEq] at hz''
      exact hz''))
  exact ⟨Q, hDfull⟩

#print axioms reference_degree_budget
#print axioms transfer_with_two_charges

end
end DLP.PaperC.SlackTransfer
