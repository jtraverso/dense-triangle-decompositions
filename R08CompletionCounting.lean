module

public import R08OrderedPrefixPacking
public import R08AdaptiveExposure

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom

set_option maxHeartbeats 1400000 in
/-- A literal readback from a completion determines its unordered
prefix. The union bound costs at most one factorial per completion. -/
theorem readback_count {ι Ω X D : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [DecidableEq X]
    {t : ℕ} {p : ι → Ω → ℝ} (hp : IsPMF p) (good : (ι → Ω) → Prop)
    (obs : (ι → Ω) → Fin t → X) (completions : Finset D) (readback : D → Finset X)
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ∀ T : Fin t → X, (∃ ω, good ω ∧ obs ω = T) → pProb p (fun ω => good ω ∧ obs ω = T) ≤ M)
    (hcomplete : ∀ ω, good ω → ∃ d ∈ completions,
      ∃ e : Fin t ≃ ↥(readback d), ∀ i, obs ω i = (e i).val) :
    pProb p good ≤ (completions.card : ℝ) * (t.factorial : ℝ) * M := by
  classical
  let event (d : D) (ω : ι → Ω) : Prop :=
    good ω ∧ ∃ e : Fin t ≃ ↥(readback d), ∀ i, obs ω i = (e i).val
  have hcover : pProb p good ≤ ∑ d ∈ completions, pProb p (event d) :=
    (pProb_mono hp (T := fun ω => ∃ d ∈ completions, event d ω) (by
      intro ω hω
      obtain ⟨d,hd,h⟩ := hcomplete ω hω
      exact ⟨d,hd,hω,h⟩)).trans (pProb_exists_le hp completions event)
  have heach (d : D) : pProb p (event d) ≤ (t.factorial : ℝ) * M := by
    let Q := Fin t ≃ ↥(readback d)
    let fiber (e : Q) (ω : ι → Ω) := good ω ∧ obs ω = fun i => (e i).val
    have hb : pProb p (event d) ≤ ∑ e, pProb p (fiber e) :=
      (pProb_mono hp (T := fun ω => ∃ e ∈ (univ : Finset Q), fiber e ω) (by
        rintro ω ⟨hω,e,he⟩
        exact ⟨e,mem_univ _,hω,funext he⟩)).trans (pProb_exists_le hp univ fiber)
    have hs (e : Q) : pProb p (fiber e) ≤ M := by
      by_cases he : ∃ ω, fiber e ω
      · exact hmass _ he
      · have hz : pProb p (fiber e) = 0 := by
          unfold pProb pE
          exact sum_eq_zero (fun ω _ => by simp [show ¬fiber e ω from fun h => he ⟨ω,h⟩])
        rw [hz]
        exact hM
    have hc : Fintype.card Q ≤ t.factorial := by
      by_cases h : Nonempty Q
      · obtain ⟨e⟩ := h
        change Fintype.card (Fin t ≃ ↥(readback d)) ≤ t.factorial
        rw [Fintype.card_equiv e,Fintype.card_fin]
      · letI : IsEmpty Q := not_nonempty_iff.mp h
        simp
    calc
      _ ≤ ∑ e, pProb p (fiber e) := hb
      _ ≤ ∑ _ : Q, M := sum_le_sum (fun e _ => hs e)
      _ = (Fintype.card Q : ℝ) * M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM
  calc
    _ ≤ ∑ d ∈ completions, pProb p (event d) := hcover
    _ ≤ ∑ _ ∈ completions, (t.factorial : ℝ) * M := sum_le_sum (fun d _ => heach d)
    _ = _ := by simp [mul_assoc]

set_option maxHeartbeats 1700000 in
/-- In the greedy model, the observed packing is read back by restricting
a completed design to triangles wholly inside the greedy subhost. -/
theorem greedy_readback_count {E : Type*} [Fintype E] [DecidableEq E] {n t : ℕ}
    (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T)
    (hthree : ∀ T ∈ H, T.card = 3) (γ : ℝ) (k : ℕ → ℝ) (ht : t ≤ n)
    (completions : Finset (Finset (Finset E)))
    (good : (Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) → Prop) :
    let p := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    let Y := frozenGreedyRun F H w γ k
    let Q := fun ω => frozenGreedyPrefix F H w γ k ω t
    let obs := fun ω (i : Fin t) => (frozenGreedyChoice F H w γ k ω (Fin.castLE ht i)).getD ∅
    (∀ ω, good ω → (Y t ω).running = true) →
    (∀ ω, good ω → ∃ D ∈ completions, D.filter (· ⊆ F) = Q ω) →
    ∀ M : ℝ, 0 ≤ M →
    (∀ T, (∃ ω, good ω ∧ obs ω = T) →
      pProb p (fun ω => ∀ i : Fin t, frozenGreedyChoice F H w γ k ω (Fin.castLE ht i) = some (T i)) ≤ M) →
    pProb p good ≤ (completions.card : ℝ) * (t.factorial : ℝ) * M := by
  classical
  intro p Y Q obs hrun hcomplete M hM hmass
  have hp := decisionTable_isPMF (fun _ : Fin n => frozenGreedyKernel w)
    (fun _ => frozenGreedyKernel_isPMF w hw)
  have hchoices (ω) (hω : good ω) (i : Fin t) :
      frozenGreedyChoice F H w γ k ω (Fin.castLE ht i) = some (obs ω i) := by
    let j := Fin.castLE ht i
    have hi : j.val < t := i.isLt
    have hr := running_prefix_of_terminal F H w γ k ω ht (hrun ω hω) (j+1) (by omega)
    obtain ⟨T,_,hT,_,_⟩ := runningGreedy_choice F H w γ k ω j hr
    change frozenGreedyChoice F H w γ k ω j = _
    simpa only [obs,show Fin.castLE ht i = j from rfl,hT,Option.getD_some]
  have hstrong (T : Fin t → Finset E) (hT : ∃ ω, good ω ∧ obs ω = T) :
      pProb p (fun ω => good ω ∧ obs ω = T) ≤ M := by
    refine (pProb_mono hp (T := fun ω => ∀ i : Fin t,
      frozenGreedyChoice F H w γ k ω (Fin.castLE ht i) = some (T i)) ?_).trans (hmass T hT)
    rintro ω ⟨hω,he⟩ i
    simpa only [he] using hchoices ω hω i
  -- Restrict the observation law to good histories in each fiber.
  refine readback_count hp good obs completions (fun D => D.filter (· ⊆ F)) hM ?_ ?_
  · exact fun _ => hstrong _
  · intro ω hω
    obtain ⟨D,hD,hread⟩ := hcomplete ω hω
    obtain ⟨⟨e,he⟩,_⟩ := runningGreedy_prefix_order F H w hthree γ k ω t ht
      (hrun ω hω) (obs ω) (hchoices ω hω)
    refine ⟨D,hD,?_⟩
    change ∃ e : Fin t ≃ ↥(D.filter (· ⊆ F)), ∀ i, obs ω i = (e i).val
    rw [hread]
    exact ⟨e,fun i => (he i).symm⟩

end DLP.Round8

#print axioms DLP.Round8.readback_count
#print axioms DLP.Round8.greedy_readback_count
