module

public import R08OrderedPrefixLaw
public import R08PrefixLikelihood
public import R08MassRounding

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom

private theorem prefix_prod_fin {n t : ℕ} (ht : t ≤ n) (f : Fin n → ℝ) :
    (∏ i : Fin n, if i.val < t then f i else 1) = ∏ i : Fin t, f (Fin.castLE ht i) := by
  rw [← prod_filter]
  symm
  refine prod_bij (fun (i : Fin t) _ => Fin.castLE ht i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _,i.isLt⟩) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ h
    exact Fin.castLE_injective ht h
  · intro i hi
    exact ⟨⟨i.val,(mem_filter.mp hi).2⟩,mem_univ _,Fin.ext rfl⟩

set_option maxHeartbeats 1800000 in
/-- The log probability of an observed ordered prefix has the
quadratic-scale factorial terms, up to the live-mass deviations and
rounding the initial mass by at most one. -/
theorem runningGreedy_quadratic_log_probability {E : Type*} [Fintype E] [DecidableEq E] {n t m : ℕ}
    (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T)
    {N γ b : ℝ} (hN : 0 < N) (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ω₀ : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (ht : t ≤ n) (hm : t ≤ m) (hbm : (m : ℝ) ≤ b) (hbm' : b ≤ (m : ℝ)+1)
    (hrun : (frozenGreedyRun F H w γ (relativeScale b) t ω₀).running = true)
    (T : Fin t → Finset E) (hT : ∀ i, frozenGreedyChoice F H w γ (relativeScale b) ω₀ (Fin.castLE ht i) = some (T i))
    (hwT : ∀ i, 0 < w (T i)) (d : Fin t → ℝ) (hd : ∀ i, |d i| ≤ γ)
    (hZ : ∀ i : Fin t, (∑ C ∈ (frozenGreedyRun F H w γ (relativeScale b) i ω₀).live, w C) =
      ((b-i.val)*relativeScale b i)*(1+d i)) :
    let P := pProb (decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)) (fun ω => ∀ i : Fin t,
      frozenGreedyChoice F H w γ (relativeScale b) ω (Fin.castLE ht i) = some (T i))
    |Real.log P - ((∑ i, Real.log (N*w (T i))) - (t : ℝ)*Real.log N -
      (3*(Real.log (m.factorial : ℝ)-Real.log ((m-t).factorial : ℝ)) - 2*t*Real.log m))| ≤
      (t : ℝ)*(γ/(1-γ))+5*t/((m : ℝ)+1-t) := by
  classical
  intro P
  let T' (i : Fin n) := if hi : i.val < t then T ⟨i.val,hi⟩ else ∅
  have hT' (i : Fin n) (hi : i.val < t) :
      frozenGreedyChoice F H w γ (relativeScale b) ω₀ i = some (T' i) := by
    have he : Fin.castLE ht (⟨i.val,hi⟩ : Fin t) = i := Fin.ext rfl
    simpa only [T',dite_eq_left hi,he] using hT ⟨i.val,hi⟩
  have hmem : (fun ω => ∀ i : Fin t,
      frozenGreedyChoice F H w γ (relativeScale b) ω (Fin.castLE ht i) = some (T i)) =
      (fun ω => ∀ i : Fin n, i.val < t → frozenGreedyChoice F H w γ (relativeScale b) ω i = some (T' i)) := by
    funext ω
    apply propext
    constructor
    · intro h i hi
      have he : Fin.castLE ht (⟨i.val,hi⟩ : Fin t) = i := Fin.ext rfl
      simpa only [T',dite_eq_left hi,he] using h ⟨i.val,hi⟩
    · intro h i
      have hlt : (Fin.castLE ht i).val < t := i.isLt
      have he : (⟨(Fin.castLE ht i).val,hlt⟩ : Fin t) = i := Fin.ext rfl
      simpa only [T',dite_eq_left hlt,he] using h (Fin.castLE ht i) hlt
  have hP : P = ∏ i : Fin t, w (T i)/(((b-i.val)*relativeScale b i)*(1+d i)) := by
    dsimp only [P]
    rw [hmem,runningGreedy_ordered_prefix_probability F H w hw γ (relativeScale b) ω₀ t ht hrun T' hT',
      prefix_prod_fin ht]
    exact prod_congr rfl (fun i _ => by simp only [T',dite_eq_left i.isLt,Fin.val_castLE,hZ i])
  let a (i : Fin t) := (b-i.val)*relativeScale b i
  have ha (i : Fin t) : 0 < a i := by
    have hi : i.val < m := i.isLt.trans_le hm
    have hi' : (i.val : ℝ) < m := by exact_mod_cast hi
    have hx : 0 < b-i.val := sub_pos.mpr (hi'.trans_le hbm)
    have hb' : 0 < b := (Nat.cast_nonneg (α := ℝ) i.val).trans_lt (hi'.trans_le hbm)
    exact mul_pos hx (pow_pos (div_pos hx hb') _)
  let L := ∑ i, Real.log (a i)
  let K := 3*(Real.log (m.factorial : ℝ)-Real.log ((m-t).factorial : ℝ)) - 2*t*Real.log m
  have hK : |L-K| ≤ 5*t/((m : ℝ)+1-t) := by
    have he : L = ∑ i ∈ range t, Real.log ((b-i)*relativeScale b i) :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log ((b-i)*relativeScale b i)) t
    rw [he]
    exact quadratic_mass_rounding b m t hbm hbm' hm
  let S := (∑ i, Real.log (N*w (T i))) - (t : ℝ)*Real.log N
  have hL : |Real.log P - (S-L)| ≤ (t : ℝ)*(γ/(1-γ)) := by
    rw [hP]
    exact prefix_transition_log_weight (fun i => w (T i)) a d hN hγ hγ₁ hwT ha hd
  change |Real.log P - (S-K)| ≤ _
  rw [show Real.log P-(S-K) = (Real.log P-(S-L)) - (L-K) by ring]
  exact (abs_sub _ _).trans (add_le_add hL hK)

end DLP.Round8

#print axioms DLP.Round8.runningGreedy_quadratic_log_probability
