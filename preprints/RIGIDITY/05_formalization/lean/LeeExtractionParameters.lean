import LeePreliminaryLabels
import ZeroClassReassembly

namespace DLP.PaperC

open Finset SimpleGraph DLP.S2GraphBridge SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

private theorem rooted_violations_sum (C : Complex V) (c : V → Fin 4) :
    (∑ u : V, (rootedLeeViolations C c u).card) = 3 * (leeBadOneEdgeTriples C c).card := by
  let X := leeBadOneEdgeTriples C c
  calc
    _ = ∑ u : V, ∑ T ∈ X, if u ∈ T then (1 : ℕ) else 0 := by
      exact sum_congr rfl fun u _ => (sum_boole (fun T => u ∈ T) X).symm
    _ = ∑ T ∈ X, ∑ u : V, if u ∈ T then (1 : ℕ) else 0 := sum_comm
    _ = ∑ _T ∈ X, 3 := by
      apply sum_congr rfl
      intro T hT
      rw [sum_boole]
      have h : (univ.filter fun u => u ∈ T) = T := by ext u; simp
      rw [h]
      exact (mem_powersetCard.mp (mem_filter.mp hT).1).2
    _ = _ := by simp [X,mul_comm]

private theorem large_value_count (f : V → ℝ) (hf : ∀ u, 0 ≤ f u) (t : ℝ) (ht : 0 < t) :
    (((univ.filter fun u => t < f u).card : ℕ) : ℝ) ≤ (∑ u : V, f u) / t := by
  let X := univ.filter fun u => t < f u
  apply (le_div_iff₀ ht).2
  calc
    _ = ∑ _u ∈ X, t := by simp [X,nsmul_eq_mul]
    _ ≤ ∑ u ∈ X, f u := sum_le_sum fun u hu => (mem_filter.mp hu).2.le
    _ ≤ ∑ u : V, f u := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => hf u

/-- Closed missing neighbors in a retained color. The vertex itself
is counted in its own color when it is retained. -/
def retainedClosedMissing (C : Complex V) (c : V → Fin 4) (W : Finset V) (u : V) (i : Fin 4) :
    Finset V := (W.filter fun v => c v = i) \ C.nbrs u

theorem retainedClosedMissing_pivot (C : Complex V) (c : V → Fin 4) (W : Finset V) (u : V) (i : Fin 4) :
    retainedClosedMissing C c W u i = pivotBlock C.graphᶜ (W.filter fun v => c v = i) u := by
  ext v
  simp only [retainedClosedMissing,pivotBlock,mem_sdiff,mem_filter,C.mem_nbrs,compl_adj]
  by_cases h : v = u
  · subst v
    simp
  · have hn : u ≠ v := Ne.symm h
    tauto

theorem retainedClosedMissing_cross (C : Complex V) (c : V → Fin 4) (W : Finset V)
    (u : V) (i : Fin 4) (hi : c u ≠ i) :
    retainedClosedMissing C c W u i = neighborhoodIn C.graphᶜ (W.filter fun v => c v = i) u := by
  ext v
  simp only [retainedClosedMissing,neighborhoodIn,mem_sdiff,mem_filter,C.mem_nbrs,compl_adj]
  constructor
  · rintro ⟨⟨hv,hc⟩,hn⟩
    exact ⟨⟨hv,hc⟩,fun he => hi (he ▸ hc),hn⟩
  · rintro ⟨⟨hv,hc⟩,_,hn⟩
    exact ⟨⟨hv,hc⟩,hn⟩

private theorem retainedClosedMissing_error (C : Complex V) (c : V → Fin 4)
    (W : Finset V) (u : V) (i : Fin 4) (r h : ℝ)
    (hu : |(leeMissingCount C c u i : ℝ) - r| ≤ h) :
    |((retainedClosedMissing C c W u i).card : ℝ) - r| ≤
      h + (((univ : Finset V) \ W).card : ℝ) := by
  let N := (univ.filter fun v => c v = i) \ C.nbrs u
  have hN : N.card = leeMissingCount C c u i := rfl
  have hret : retainedClosedMissing C c W u i = N ∩ W := by
    ext v
    simp only [retainedClosedMissing,N,mem_filter,mem_univ,mem_sdiff,mem_inter,true_and]
    tauto
  have hl : ((N \ W).card : ℝ) ≤ ((univ \ W).card : ℝ) := by
    exact_mod_cast card_le_card (sdiff_subset_sdiff_left W (subset_univ N))
  have he : ((N \ W).card : ℝ) + (N ∩ W).card = N.card := by
    exact_mod_cast card_sdiff_add_card_inter N W
  rw [hret]
  calc
    _ ≤ |((N ∩ W).card : ℝ) - N.card| + |(N.card : ℝ) - r| := abs_sub_le _ _ _
    _ = ((N \ W).card : ℝ) + |(N.card : ℝ) - r| := by
      rw [show ((N ∩ W).card : ℝ) - N.card = -((N \ W).card : ℝ) by linarith only [he],
        abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ _ := by rw [hN]; linarith only [hl,hu]

/-- A single set satisfies the four degree caps and the rooted
violation cap. The parameter is any positive upper bound on the
square-root scale of the slack. -/
theorem lee_common_extraction_set (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (ε : ℝ) (hε : 0 < ε) (hn : 0 < Fintype.card V) :
    let n : ℝ := Fintype.card V
    let s : ℝ := 2 * (D : ℝ) + 4 * (M : ℝ) - n
    s ≤ ε^2*n → ((leeBadOneEdgeTriples C c).card : ℝ) ≤ 3*n^2*s →
    ∃ W : Finset V,
      (((univ : Finset V) \ W).card : ℝ) ≤ 1145*ε*n ∧
      (∀ u ∈ W, ∀ i,
        |((retainedClosedMissing C c W u i).card : ℝ) - (D : ℝ)/4| ≤ 1146*ε*n) ∧
      (∀ u ∈ W, ((rootedLeeViolations C c u).card : ℝ) ≤ ε*n^2) ∧
      ∀ i, |((W.filter fun u => c u = i).card : ℝ) - n/4| ≤ 1145*ε*n + 70*s := by
  intro n s hs hX
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  obtain ⟨W₀,hW₀,hdeg⟩ :=
    lee_prune_degree_profile C c hface D M hclass hD hM (ε*n) (mul_pos hε hn')
  have ha : (((univ : Finset V) \ W₀).card : ℝ) ≤ 1136*ε*n := by
    change (((univ : Finset V) \ W₀).card : ℝ) ≤ 1136*n*s/(ε*n) at hW₀
    have h := (le_div_iff₀ (mul_pos hε hn')).mp hW₀
    apply (le_of_mul_le_mul_right _ (mul_pos hε hn'))
    nlinarith only [h,mul_le_mul_of_nonneg_left hs (show 0 ≤ 1136*n by positivity)]
  let R := univ.filter fun u => ε*n^2 < ((rootedLeeViolations C c u).card : ℝ)
  have hsum : (∑ u : V, ((rootedLeeViolations C c u).card : ℝ)) =
      3*((leeBadOneEdgeTriples C c).card : ℝ) := by
    exact_mod_cast rooted_violations_sum C c
  have hεn : 0 < ε*n^2 := mul_pos hε (sq_pos_of_pos hn')
  have hR : (R.card : ℝ) ≤ 9*ε*n := by
    have hh := (le_div_iff₀ hεn).mp (large_value_count
      (fun u => ((rootedLeeViolations C c u).card : ℝ)) (fun _ => Nat.cast_nonneg _) _ hεn)
    apply (le_of_mul_le_mul_right _ hεn)
    nlinarith only [hh,hsum,hX,mul_le_mul_of_nonneg_left hs (show 0 ≤ 9*n^2 by positivity)]
  let W := W₀ \ R
  have hwdel : ((univ \ W).card : ℝ) ≤ 1145*ε*n := by
    have hsub : (univ \ W) ⊆ (univ \ W₀) ∪ R := by
      intro u hu
      simp only [W,mem_sdiff,mem_univ,true_and,mem_union] at hu ⊢
      tauto
    have hc : ((univ \ W).card : ℝ) ≤ ((univ \ W₀).card : ℝ) + R.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith only [hc,ha,hR]
  refine ⟨W,hwdel,?_,?_,?_⟩
  · intro u hu i
    have hh := retainedClosedMissing_error C c W u i ((D : ℝ)/4) (ε*n) (hdeg u (mem_sdiff.mp hu).1 i)
    linarith only [hh,hwdel]
  · intro u hu
    exact le_of_not_gt fun hv => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,hv⟩)
  · intro i
    let A := univ.filter fun u => c u = i
    have hA : (W.filter fun u => c u = i) = A ∩ W := by ext u; simp [A,and_comm]
    have hh := (lee_simultaneous_degree_profile C c hface D M hclass hD hM).2.1 i
    have hfull : A.card = Fintype.card (ColourClass c i) :=
      (Fintype.card_of_subtype A (fun u => by simp [A])).symm
    change |(Fintype.card (ColourClass c i) : ℝ) - n/4| ≤ 70*s at hh
    rw [← hfull] at hh
    have he : ((A \ W).card : ℝ) + (A ∩ W).card = A.card := by
      exact_mod_cast card_sdiff_add_card_inter A W
    have hl : ((A \ W).card : ℝ) ≤ ((univ \ W).card : ℝ) := by
      exact_mod_cast card_le_card (sdiff_subset_sdiff_left W (subset_univ A))
    rw [hA]
    calc
      _ ≤ |((A ∩ W).card : ℝ) - A.card| + |(A.card : ℝ) - n/4| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [show ((A ∩ W).card : ℝ) - A.card = -((A \ W).card : ℝ) by linarith only [he],
          abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
        linarith only [hh,hl,hwdel]

/-- The per-step tripartite edit cap. -/
def leeTripartiteStepCap (Q L : ℕ) : ℕ := (1 + 16*Q^2)*L

/-- The coefficient reserving enough degree for the first side of
every tripartite pivot, including the crossings to earlier blocks. -/
def leeExtractionReserve (Q : ℕ) : ℕ := Q*(5+16*Q^2)

/-- A single integer reserve inequality supplies the rational pivot
conditions for all three rectangles. -/
theorem lee_tripartite_parameter_choice
    (n Q m L A B C : ℕ) (hQ : 2 ≤ Q) (hm : 0 < m)
    (hscale : n ≤ Q*m) (hA : A ≤ n) (hB : B ≤ n) (hC : C ≤ n)
    (hbudget : leeExtractionReserve Q * L ≤ m*m) :
    let τ : ℚ := 2*(L : ℚ)/((m : ℚ)*m)
    let K := leeTripartiteStepCap Q L
    0 ≤ τ ∧ τ < 1/4 ∧
      (2*(L : ℚ) ≤ τ*((m : ℚ)*m)) ∧
      ((L : ℚ) + 4*τ*A*((B : ℚ)+C) ≤ K) ∧ A < (Q+1)*m ∧
      ((m : ℚ) + 2*τ*A + ((Q*K : ℕ) : ℚ)/m ≤ ((2*m : ℕ) : ℚ)) := by
  intro τ K
  let m' : ℚ := m
  let Q' : ℚ := Q
  let L' : ℚ := L
  have hm' : 0 < m' := Nat.cast_pos.mpr hm
  have hQ' : 2 ≤ Q' := by dsimp [Q']; exact_mod_cast hQ
  have hL' : 0 ≤ L' := Nat.cast_nonneg _
  have hA' : (A : ℚ) ≤ Q'*m' := by
    dsimp [Q',m']
    exact_mod_cast hA.trans hscale
  have hB' : (B : ℚ) ≤ Q'*m' := by
    dsimp [Q',m']
    exact_mod_cast hB.trans hscale
  have hC' : (C : ℚ) ≤ Q'*m' := by
    dsimp [Q',m']
    exact_mod_cast hC.trans hscale
  have hK : (K : ℚ) = (1+16*Q'^2)*L' := by simp [K,leeTripartiteStepCap,Q',L']
  have hR : Q'*(5+16*Q'^2)*L' ≤ m'*m' := by
    simpa only [leeExtractionReserve,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Q',L',m']
      using (show ((leeExtractionReserve Q * L : ℕ) : ℚ) ≤ ((m*m : ℕ) : ℚ) by exact_mod_cast hbudget)
  have hR' : Q'*(4*L'+(K : ℚ)) ≤ m'*m' := by rw [hK]; nlinarith only [hR]
  have he : τ*(m'*m') = 2*L' := div_mul_cancel₀ _ (mul_pos hm' hm').ne'
  have hτ : 0 ≤ τ := div_nonneg (by positivity) (mul_pos hm' hm').le
  have hstrict : 8*L' < m'*m' := by
    by_cases hL : L' = 0
    · rw [hL,mul_zero]
      exact mul_pos hm' hm'
    · have hpos : 0 < L' := lt_of_le_of_ne hL' (Ne.symm hL)
      have hcoef : (8 : ℚ) < Q'*(5+16*Q'^2) := by
        have hh := mul_le_mul_of_nonneg_left (show (5 : ℚ) ≤ 5+16*Q'^2 by
            linarith only [sq_nonneg Q'])
          (by linarith only [hQ'] : 0 ≤ Q')
        linarith only [hh,hQ']
      exact (mul_lt_mul_of_pos_right hcoef hpos).trans_le hR
  have hτlt : τ < 1/4 := by
    refine (div_lt_iff₀ (mul_pos hm' hm')).2 ?_
    linarith only [hstrict]
  have hprod : (A : ℚ)*((B : ℚ)+C) ≤ (Q'*m')*(2*(Q'*m')) :=
    mul_le_mul hA' (by linarith only [hB',hC']) (by positivity)
      (hA'.trans' (Nat.cast_nonneg _))
  have hcost : (L : ℚ)+4*τ*A*((B : ℚ)+C) ≤ K := by
    have hh := mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num : (0 : ℚ) ≤ 4) hτ)
    have hid : 4*τ*(Q'*m'*(2*(Q'*m'))) = 16*Q'^2*L' := by
      calc
        _ = (8*Q'^2)*(τ*(m'*m')) := by ring
        _ = _ := by rw [he]; ring
    rw [hid] at hh
    rw [hK]
    linarith only [hh]
  have hthird : m' + 2*τ*A + ((Q*K : ℕ) : ℚ)/m' ≤ 2*m' := by
    have hh := mul_le_mul_of_nonneg_left hA' (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2) hτ)
    have hmul := mul_le_mul_of_nonneg_right hh hm'.le
    have hid : (2*τ*(Q'*m'))*m' = 4*Q'*L' := by
      calc
        _ = (2*Q')*(τ*(m'*m')) := by ring
        _ = _ := by rw [he]; ring
    rw [hid] at hmul
    apply (le_of_mul_le_mul_right _ hm')
    rw [add_mul,add_mul,div_mul_cancel₀ _ hm'.ne',Nat.cast_mul]
    nlinarith only [hmul,hR']
  have hnq : A < (Q+1)*m := by
    rw [Nat.add_mul,one_mul]
    exact (hA.trans hscale).trans_lt (Nat.lt_add_of_pos_right hm)
  exact ⟨hτ,hτlt,he.ge,hcost,hnq,by simpa only [Nat.cast_mul,Nat.cast_ofNat,m'] using hthird⟩

theorem lee_positive_parameter_start (n Q m L A B : ℕ)
    (hm : 0 < m) (hscale : n ≤ Q*m) (hA : A ≤ n) (hB : m ≤ B)
    (hbudget : Q*L ≤ m*m) : A*L < (2*m)*B*m := by
  calc
    _ ≤ (Q*m)*L := Nat.mul_le_mul_right _ (hA.trans hscale)
    _ = (Q*L)*m := by ring
    _ ≤ (m*m)*m := Nat.mul_le_mul_right _ hbudget
    _ < 2*((m*m)*m) := by
      have h := Nat.mul_pos (Nat.mul_pos hm hm) hm
      omega
    _ = (2*m)*m*m := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)

/-- One smallness condition pays for the degree loss and for every
tripartite reserve. The floor bounds the integer violation counts. -/
theorem lee_extraction_scales (n D Q : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hD : 32 ≤ D) (hDlarge : 64*n ≤ Q*D)
    (hsmall : ε * (((1146*Q + leeExtractionReserve Q * Q^2 : ℕ) : ℝ)) ≤ 1) :
    let m := D/16
    let L := ⌊ε*(n : ℝ)^2⌋₊
    0 < m ∧ n ≤ Q*m ∧ 4*(m : ℝ) ≤ (D : ℝ)/4 ∧
      1146*ε*(n : ℝ) ≤ m ∧ leeExtractionReserve Q * L ≤ m*m ∧
      ∀ k : ℕ, (k : ℝ) ≤ ε*(n : ℝ)^2 → k ≤ L := by
  intro m L
  have hm : 0 < m := by dsimp [m]; omega
  have hDb : D ≤ 32*m := by dsimp [m]; omega
  have hs : n ≤ Q*m := by
    have hmul : 64*n ≤ 32*(Q*m) := hDlarge.trans
      (by simpa only [Nat.mul_assoc, Nat.mul_left_comm Q 32 m] using Nat.mul_le_mul_left Q hDb)
    omega
  have hs' : (n : ℝ) ≤ (Q : ℝ)*m := by exact_mod_cast hs
  have hDm : (16*m : ℕ) ≤ D := by dsimp [m]; omega
  have hDm' : 4*(m : ℝ) ≤ (D : ℝ)/4 := by
    have hd : (16 : ℝ)*(m : ℝ) ≤ D := by exact_mod_cast hDm
    linarith only [hd]
  let R := leeExtractionReserve Q
  have hsum : ε*(1146*(Q : ℝ)+(R : ℝ)*(Q : ℝ)^2) ≤ 1 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,R] using hsmall
  have hcap₁ : 1146*ε*(Q : ℝ) ≤ 1 := by
    nlinarith only [hsum,show 0 ≤ ε*(R : ℝ)*(Q : ℝ)^2 by positivity]
  have hcap₂ : ε*(R : ℝ)*(Q : ℝ)^2 ≤ 1 := by
    nlinarith only [hsum,show 0 ≤ 1146*ε*(Q : ℝ) by positivity]
  have hdeg : 1146*ε*(n : ℝ) ≤ m := by
    calc
      _ ≤ 1146*ε*((Q : ℝ)*m) := mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = (1146*ε*(Q : ℝ))*(m : ℝ) := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcap₁ (Nat.cast_nonneg m)
  have hL : (L : ℝ) ≤ ε*(n : ℝ)^2 := Nat.floor_le (by positivity)
  have hcost : (R : ℝ)*(L : ℝ) ≤ (m : ℝ)*(m : ℝ) := by
    calc
      _ ≤ (R : ℝ)*(ε*(n : ℝ)^2) := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
      _ ≤ (R : ℝ)*(ε*((Q : ℝ)*m)^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hs' 2) hε)
          (Nat.cast_nonneg _)
      _ = (ε*(R : ℝ)*(Q : ℝ)^2)*(m : ℝ)^2 := by ring
      _ ≤ _ := by simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hcap₂ (sq_nonneg (m : ℝ))
  exact ⟨hm,hs,hDm',hdeg,by exact_mod_cast hcost,fun k hk => (Nat.le_floor_iff (by positivity)).2 hk⟩

/-- Uniform finite conditions shared by the three extraction families. -/
structure LeeExtractionCaps (C : Complex V) (c : V → Fin 4) (W : Finset V)
    (Q m L : ℕ) : Prop where
  q_pos : 2 ≤ Q
  min_pos : 0 < m
  scale : Fintype.card V ≤ Q*m
  reserve : leeExtractionReserve Q * L ≤ m*m
  degree : ∀ u ∈ W, ∀ i, 2*m ≤ (retainedClosedMissing C c W u i).card
  violations : ∀ u ∈ W, (rootedLeeViolations C c u).card ≤ L
  class_size : ∀ i, m ≤ (W.filter fun u => c u = i).card

theorem lee_caps_on_common_set (C : Complex V) (c : V → Fin 4) (W : Finset V)
    (D Q : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hn : 0 < Fintype.card V) (hQ : 2 ≤ Q)
    (hD : 32 ≤ D) (hDlarge : 64 * Fintype.card V ≤ Q*D)
    (hsmall : ε * (((1146*Q + leeExtractionReserve Q * Q^2 : ℕ) : ℝ)) ≤ 1)
    (hdel : (((univ : Finset V) \ W).card : ℝ) ≤ 1145*ε*(Fintype.card V : ℝ))
    (hdeg : ∀ u ∈ W, ∀ i,
      |((retainedClosedMissing C c W u i).card : ℝ) - (D : ℝ)/4| ≤ 1146*ε*(Fintype.card V : ℝ))
    (hviol : ∀ u ∈ W, ((rootedLeeViolations C c u).card : ℝ) ≤ ε*(Fintype.card V : ℝ)^2) :
    LeeExtractionCaps C c W Q (D/16) ⌊ε*(Fintype.card V : ℝ)^2⌋₊ := by
  let m := D/16
  obtain ⟨hm,hscale,hmD,hcap,hreserve,hL⟩ :=
    lee_extraction_scales (Fintype.card V) D Q ε hε hD hDlarge hsmall
  have hdeg' (u : V) (hu : u ∈ W) (i : Fin 4) :
      2*m ≤ (retainedClosedMissing C c W u i).card := by
    have h : 2*(m : ℝ) ≤ ((retainedClosedMissing C c W u i).card : ℝ) := by
      linarith only [hmD,hcap,(abs_le.mp (hdeg u hu i)).1,Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast h
  have hW : W.Nonempty := by
    by_contra hnW
    have hW₀ := not_nonempty_iff_eq_empty.mp hnW
    rw [hW₀,sdiff_empty,card_univ] at hdel
    have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
    have hfactor : (1 : ℝ) ≤ 1145*ε := by
      apply (le_of_mul_le_mul_right _ hn')
      simpa only [one_mul] using hdel
    have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hh := mul_le_mul_of_nonneg_left hQ' (show 0 ≤ 1146*ε by positivity)
    push_cast at hsmall
    have hn' := show 0 ≤ ε*(leeExtractionReserve Q : ℝ)*(Q : ℝ)^2 by positivity
    nlinarith only [hfactor,hh,hsmall,hn']
  obtain ⟨u,hu⟩ := hW
  refine ⟨hQ,hm,hscale,hreserve,hdeg',fun v hv => hL _ (hviol v hv),?_⟩
  intro i
  exact (Nat.le_mul_of_pos_left m (by decide : 0 < 2)).trans
    ((hdeg' u hu i).trans (card_le_card sdiff_subset))

namespace LeeExtractionCaps

variable {C : Complex V} {c : V → Fin 4} {W : Finset V} {Q m L : ℕ}

private theorem cross_degree (h : LeeExtractionCaps C c W Q m L)
    (u : V) (hu : u ∈ W) (i : Fin 4) (hi : c u ≠ i) :
    2*m ≤ (neighborhoodIn C.graphᶜ (W.filter fun v => c v = i) u).card := by
  rw [← retainedClosedMissing_cross C c W u i hi]
  exact h.degree u hu i

private theorem cross_error (H r : ℝ)
    (hprofile : ∀ u ∈ W, ∀ i, |((retainedClosedMissing C c W u i).card : ℝ) - r| ≤ H)
    (i j : Fin 4) (hij : i ≠ j) :
    (∑ u ∈ W.filter (fun v => c v = i),
      |((neighborhoodIn C.graphᶜ (W.filter fun v => c v = j) u).card : ℝ) - r|) ≤
        ((W.filter fun v => c v = i).card : ℝ)*H := by
  calc
    _ ≤ ∑ u ∈ W.filter (fun v => c v = i), H := by
      apply sum_le_sum
      intro u hu
      obtain ⟨hw,hcu⟩ := mem_filter.mp hu
      rw [← retainedClosedMissing_cross C c W u j (fun e => hij (hcu.symm.trans e))]
      exact hprofile u hw j
    _ = _ := by simp [nsmul_eq_mul]

private theorem internal_error (H r : ℝ)
    (hprofile : ∀ u ∈ W, ∀ i, |((retainedClosedMissing C c W u i).card : ℝ) - r| ≤ H)
    (i : Fin 4) :
    (∑ u ∈ W.filter (fun v => c v = i),
      |((pivotBlock C.graphᶜ (W.filter fun v => c v = i) u).card : ℝ) - r|) ≤
        ((W.filter fun v => c v = i).card : ℝ)*H := by
  calc
    _ ≤ ∑ u ∈ W.filter (fun v => c v = i), H := by
      apply sum_le_sum
      intro u hu
      rw [← retainedClosedMissing_pivot C c W u i]
      exact hprofile u (mem_filter.mp hu).1 i
    _ = _ := by simp [nsmul_eq_mul]

private theorem zero_paths_at_most (h : LeeExtractionCaps C c W Q m L)
    (u : V) (hu : u ∈ W) :
    (((inducedThreePaths C.graphᶜ (W.filter fun v => c v = 0)).filter fun T => u ∈ T).card) ≤ L := by
  refine (card_le_card ?_).trans (h.violations u hu)
  intro T hT
  obtain ⟨hT,hTu⟩ := mem_filter.mp hT
  have hs : W.filter (fun v => c v = 0) ⊆ zeroColorVertices c := by
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  obtain ⟨hcard,hpath⟩ := mem_filter.mp hT
  obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hcard
  have hpaths : T ∈ inducedThreePaths C.graphᶜ (zeroColorVertices c) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans hs,hc⟩,hpath⟩
  rw [zero_class_paths_eq] at hpaths
  exact mem_filter.mpr ⟨(mem_filter.mp hpaths).1,hTu⟩

/-- The common retained zero class admits a full internal partition
with an integer edit budget. -/
theorem zero_partition (h : LeeExtractionCaps C c W Q m L) :
    let U := W.filter fun v => c v = 0
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = U ∧
      (∀ B ∈ P, m ≤ B.card) ∧ P.card*m ≤ U.card ∧
      (extractedBlockEdits C.graphᶜ U ∅ P).card ≤ Q*(1+Q)*L := by
  intro U
  have hU : U.Nonempty := card_pos.mp (h.min_pos.trans_le (h.class_size 0))
  have hsize (u : V) (hu : u ∈ U) : m+m ≤ (pivotBlock C.graphᶜ U u).card := by
    rw [← retainedClosedMissing_pivot C c W u 0,← two_mul]
    exact h.degree u (mem_filter.mp hu).1 0
  obtain ⟨P,R,hpair,hres,hcover,hmin,hcount,hstop,he⟩ := capped_pivot_extraction C.graphᶜ U m L
    (fun u hu => h.zero_paths_at_most u (mem_filter.mp hu).1)
  have hnon : P.Nonempty := by
    by_contra hnot
    have hP := not_nonempty_iff_eq_empty.mp hnot
    have hRU : R = U := by simpa only [hP,biUnion_empty,empty_union] using hcover
    obtain ⟨u,hu⟩ := hU
    have hs := hstop u (hRU.symm ▸ hu)
    rw [hRU] at hs
    have hd := hsize u hu
    omega
  have hgap : R.card*m ≤ P.card*L :=
    (residual_card_mul_gap_le_edits C.graphᶜ U R P m m hres hcover hsize hstop).trans he
  obtain ⟨F,hFdis,hFcover,hFcount,hFmin,hFcost⟩ :=
    reassemble_extracted_blocks C.graphᶜ U U R Subset.rfl P hpair hres hcover hnon m hmin
  have hU' : U.card ≤ Q*m := (card_le_univ U).trans h.scale
  have hPc : P.card ≤ Q := Nat.le_of_mul_le_mul_right (hcount.trans hU') h.min_pos
  have hR : U.card*R.card ≤ Q*(Q*L) := by
    calc
      _ ≤ (Q*m)*R.card := Nat.mul_le_mul_right _ hU'
      _ = Q*(R.card*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hgap.trans (Nat.mul_le_mul_right L hPc))
  refine ⟨F,hFdis,hFcover,hFmin,by rwa [hFcount],?_⟩
  simp only [sdiff_self,bot_eq_empty,card_empty,zero_add] at hFcost
  calc
    _ ≤ P.card*L + U.card*R.card := hFcost.trans (Nat.add_le_add_right he _)
    _ ≤ Q*L + Q*(Q*L) := Nat.add_le_add (Nat.mul_le_mul_right _ hPc) hR
    _ = _ := by ring

theorem scaled_violation_cap (h : LeeExtractionCaps C c W Q m L) : Q*L ≤ m*m := by
  have hcoeff : Q ≤ leeExtractionReserve Q := by
    unfold leeExtractionReserve
    simpa only [mul_one] using Nat.mul_le_mul_left Q (show 1 ≤ 5+16*Q^2 by omega)
  exact (Nat.mul_le_mul_right _ hcoeff).trans h.reserve

theorem positive_start (h : LeeExtractionCaps C c W Q m L) (i : Fin 4) :
    (W.filter fun v => c v = 0).card * L <
      (2*m)*(W.filter fun v => c v = i).card*m :=
  lee_positive_parameter_start (Fintype.card V) Q m L _ _ h.min_pos
    h.scale (card_le_univ _) (h.class_size i) h.scaled_violation_cap

/-- The coupled system obtained at the shared thresholds, with its
internal and cross-color edit costs still recorded separately. -/
theorem positive_coupling (h : LeeExtractionCaps C c W Q m L) (i : Fin 4) (hi : i ≠ 0)
    (H r : ℝ)
    (hprofile : ∀ u ∈ W, ∀ j, |((retainedClosedMissing C c W u j).card : ℝ) - r| ≤ H) :
    let U := W.filter fun u => c u = 0
    let X := W.filter fun u => c u = i
    let E : ℕ := (Q+Q^2*(Q+1))*L
    let Z := (((X.card : ℝ)*H + 2*E) / (m : ℝ))
    let F := (U.card : ℝ) * (H + Z + 2*((L : ℝ)+E)*Q/((m : ℝ)+m))
    ∃ (P : Finset (Finset V)) (partner : V → Finset V),
      (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = X ∧ P.card ≤ Q ∧
      (∀ B ∈ P, m ≤ B.card ∧ |(B.card : ℝ)-r| ≤ Z) ∧
      (∀ u ∈ U, partner u ∈ P) ∧
      (extractedBlockEdits C.graphᶜ X ∅ P).card ≤ E ∧
      ((bipartiteRowEdits C.graphᶜ U X partner).card : ℝ) ≤ F ∧
      ∀ B ∈ P, |((U.filter fun u => partner u = B).card : ℝ)-r| ≤ ((X.card : ℝ)*H+F)/m := by
  intro U X E Z F
  have hU : U.Nonempty := card_pos.mp (h.min_pos.trans_le (h.class_size 0))
  have hrow (u : V) (hu : u ∈ U) : m+m ≤ (neighborhoodIn C.graphᶜ X u).card := by
    rw [← two_mul]
    exact h.cross_degree u (mem_filter.mp hu).1 i (fun e => hi (e.symm.trans (mem_filter.mp hu).2))
  have hcol (v : V) (hv : v ∈ X) : 2*m ≤ (neighborhoodIn C.graphᶜ U v).card :=
    h.cross_degree v (mem_filter.mp hv).1 0 (fun e => hi ((mem_filter.mp hv).2.symm.trans e))
  obtain ⟨P,k,partner,hdis,hcov,hmin,hcount,hp,_,_,hk,he,hz,hf,hpartner⟩ :=
    zero_positive_coupled_partition C c i hi U X hU (fun _ hu => (mem_filter.mp hu).2)
      (fun _ hu => (mem_filter.mp hu).2) (2*m) m m L h.min_pos hcol hrow
      (fun u hu => h.violations u (mem_filter.mp hu).1) (h.positive_start i) r
  let e := P.card*L + X.card*k
  let A := ∑ v ∈ X, |((pivotBlock C.graphᶜ X v).card : ℝ)-r|
  let DU := ∑ u ∈ U, |((neighborhoodIn C.graphᶜ X u).card : ℝ)-r|
  let DV := ∑ v ∈ X, |((neighborhoodIn C.graphᶜ U v).card : ℝ)-r|
  have hX : X.card ≤ Q*m := (card_le_univ _).trans h.scale
  have hU' : U.card ≤ Q*m := (card_le_univ _).trans h.scale
  have hP : P.card ≤ Q := Nat.le_of_mul_le_mul_right (hcount.trans hX) h.min_pos
  have hk' : m*k ≤ Q*(Q+1)*L := by
    have hh : m*(Q* (Q+1)*L) = (Q*m)*(L+Q*L) := by ring
    have he := (Nat.mul_le_mul hU' (Nat.add_le_add_left (Nat.mul_le_mul_right L hP) L))
    have hle : m*(m*k) ≤ 2*m*k*m := by
      have hsum : 2*m*k*m = m*(m*k) + m*(m*k) := by ring
      rw [hsum]
      exact Nat.le_add_right _ _
    have hp : m*(m*k) ≤ m*(Q*(Q+1)*L) := by
      rw [hh]
      exact hle.trans (hk.trans he)
    exact Nat.le_of_mul_le_mul_left hp h.min_pos
  have he' : e ≤ E := by
    have hx : X.card*k ≤ Q*(Q*(Q+1)*L) := by
      calc
        _ ≤ (Q*m)*k := Nat.mul_le_mul_right _ hX
        _ = Q*(m*k) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hk'
    change P.card*L + X.card*k ≤ (Q+Q^2*(Q+1))*L
    refine (Nat.add_le_add (Nat.mul_le_mul_right _ hP) hx).trans_eq ?_
    ring
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr h.min_pos
  have heR : (e : ℝ) ≤ E := Nat.cast_le.mpr he'
  have hpR : (P.card : ℝ) ≤ Q := by exact_mod_cast hP
  have hA : A ≤ (X.card : ℝ)*H := internal_error H r hprofile i
  have hDU : DU ≤ (U.card : ℝ)*H := cross_error H r hprofile 0 i (Ne.symm hi)
  have hDV : DV ≤ (X.card : ℝ)*H := cross_error H r hprofile i 0 hi
  have hZ : (A+2*(e : ℝ))/m ≤ Z := by
    apply div_le_div_of_nonneg_right _ hm'.le
    linarith only [hA,heR]
  have hterm : 2*((L : ℝ)+e)*P.card/((m : ℝ)+m) ≤ 2*((L : ℝ)+E)*Q/((m : ℝ)+m) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul _ hpR (Nat.cast_nonneg _) (by positivity)
    linarith only [heR]
  have hf' : DU+(U.card : ℝ)*((A+2*(e : ℝ))/m+2*((L : ℝ)+e)*P.card/((m : ℝ)+m)) ≤ F := by
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hZ hterm) (Nat.cast_nonneg (α := ℝ) U.card)
    dsimp only [F]
    nlinarith only [hDU,hmul]
  refine ⟨P,partner,hdis,hcov,hP,fun B hB => ⟨hmin B hB,(hz B hB).trans hZ⟩,
    hp,he.trans he',hf.trans hf',?_⟩
  intro B hB
  apply (le_div_iff₀ hm').2
  have hB' : (m : ℝ) ≤ B.card := by exact_mod_cast hmin B hB
  have hmul := mul_le_mul_of_nonneg_left hB'
    (abs_nonneg (((U.filter fun u => partner u = B).card : ℝ)-r))
  have hh := hpartner B hB
  linarith only [hmul,hh,hDV,hf']

/-- The common caps imply the natural degree, violation and pivot
inequalities of the tripartite extraction theorem. -/
theorem tripartite_extraction (h : LeeExtractionCaps C c W Q m L) :
    Nonempty (TripartiteExtractionResult C.graphᶜ (W.filter fun v => c v = 1)
      (W.filter fun v => c v = 2) (W.filter fun v => c v = 3)
      m m (2*m) (leeTripartiteStepCap Q L)) := by
  let A := W.filter fun v => c v = 1
  let B := W.filter fun v => c v = 2
  let T := W.filter fun v => c v = 3
  let τ : ℚ := 2*(L : ℚ)/((m : ℚ)*m)
  obtain ⟨hτ₀,hτ,hden,hcost,hq,hthird⟩ := lee_tripartite_parameter_choice
    (Fintype.card V) Q m L A.card B.card T.card h.q_pos h.min_pos h.scale
    (card_le_univ _) (card_le_univ _) (card_le_univ _) h.reserve
  have hcol (i j : Fin 4) (hij : i ≠ j) (u : V) (hu : u ∈ W.filter fun v => c v = i) :
      2*m ≤ (neighborhoodIn C.graphᶜ (W.filter fun v => c v = j) u).card :=
    h.cross_degree u (mem_filter.mp hu).1 j (fun e => hij ((mem_filter.mp hu).2.symm.trans e))
  refine capped_tripartite_extraction C c A B T ?_
    (fun _ hu => (mem_filter.mp hu).2) (fun _ hu => (mem_filter.mp hu).2)
    (fun _ hu => (mem_filter.mp hu).2) m m (2*m) L (leeTripartiteStepCap Q L) Q h.min_pos ?_ ?_
    (hcol 2 1 (by decide)) (hcol 3 1 (by decide))
    (fun u hu => h.violations u (mem_filter.mp hu).1)
    τ hτ₀ hτ hden hcost hq hthird
  · exact card_pos.mp (h.min_pos.trans_le (h.class_size 1))
  · intro u hu
    rw [← two_mul]
    exact hcol 1 2 (by decide) u hu
  · intro u hu
    rw [← two_mul]
    exact hcol 1 3 (by decide) u hu

/-- The shared reserve bounds every tripartite remainder, including
the two reverse degree estimates. Reattachment preserves the count. -/
theorem tripartite_reattached (h : LeeExtractionCaps C c W Q m L) :
    let A := W.filter fun v => c v = 1
    let B := W.filter fun v => c v = 2
    let T := W.filter fun v => c v = 3
    let E := Q*(1+6*Q)*leeTripartiteStepCap Q L
    ∃ (q : ℕ) (a b d : V → Option ℕ),
      0 < q ∧ q ≤ Q ∧
      validTripartiteLabels A a q m ∧ validTripartiteLabels B b q m ∧ validTripartiteLabels T d q m ∧
      tripartiteRemainder A a = ∅ ∧ tripartiteRemainder B b = ∅ ∧ tripartiteRemainder T d = ∅ ∧
      tripartiteEditCount C.graphᶜ A B T a b d ≤ E := by
  intro A B T E
  let K := leeTripartiteStepCap Q L
  obtain ⟨p⟩ := h.tripartite_extraction
  have hnA : A.card ≤ Q*m := (card_le_univ _).trans h.scale
  have hnB : B.card ≤ Q*m := (card_le_univ _).trans h.scale
  have hnT : T.card ≤ Q*m := (card_le_univ _).trans h.scale
  have hq : p.q ≤ Q := Nat.le_of_mul_le_mul_right (p.block_count.trans hnA) h.min_pos
  have hqK : p.q*K ≤ Q*K := Nat.mul_le_mul_right _ hq
  have hK : Q*K ≤ m*m := by
    apply le_trans _ h.reserve
    unfold K leeTripartiteStepCap leeExtractionReserve
    calc
      _ = (Q*(1+16*Q^2))*L := by ring
      _ ≤ _ := Nat.mul_le_mul_right L (Nat.mul_le_mul_left Q (by omega))
  let RA := (tripartiteRemainder A p.a).card
  let RB := (tripartiteRemainder B p.b).card
  let RT := (tripartiteRemainder T p.c).card
  have hRA : RA*m ≤ Q*K := p.remainingA.trans hqK
  have hRA' : RA ≤ m := Nat.le_of_mul_le_mul_right (hRA.trans hK) h.min_pos
  have htail (x : ℕ) (hx : x*(2*m) ≤ x*RA+p.q*K) : x*m ≤ Q*K := by
    nlinarith only [hx,Nat.mul_le_mul_left x hRA',hqK]
  have hRB : RB*m ≤ Q*K := htail RB p.remainingB
  have hRT : RT*m ≤ Q*K := htail RT p.remainingC
  have hcross (x y z : ℕ) (hx : x*m ≤ Q*K) (hy : y ≤ Q*m) (hz : z ≤ Q*m) :
      x*(y+z) ≤ (2*Q)*(Q*K) := by
    calc
      _ ≤ x*(Q*m+Q*m) := Nat.mul_le_mul_left _ (Nat.add_le_add hy hz)
      _ = (2*Q)*(x*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hx
  obtain ⟨a,b,d,ha,hb,hd,hA,hB,hT,_,_,_,he⟩ := p.reattach
  refine ⟨p.q,a,b,d,p.q_pos,hq,ha,hb,hd,hA,hB,hT,he.trans ?_⟩
  have h₁ := hcross RA B.card T.card hRA hnB hnT
  have h₂ := hcross RB A.card T.card hRB hnA hnT
  have h₃ := hcross RT A.card B.card hRT hnA hnB
  change p.q*K + RA*(B.card+T.card) + RB*(A.card+T.card) + RT*(A.card+B.card) ≤ Q*(1+6*Q)*K
  nlinarith only [hqK,h₁,h₂,h₃]

/-- Block sizes of any completed internal extraction, using a retained
degree cap and the certified unordered edits. -/
theorem internal_block_width (i : Fin 4) (r H : ℝ)
    (hprofile : ∀ u ∈ W, ∀ j, |((retainedClosedMissing C c W u j).card : ℝ)-r| ≤ H)
    (P : Finset (Finset V)) (E : ℕ) (hm : 0 < m)
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hcover : P.biUnion id = W.filter fun v => c v = i)
    (hmin : ∀ B ∈ P, m ≤ B.card)
    (he : (extractedBlockEdits C.graphᶜ (W.filter fun v => c v = i) ∅ P).card ≤ E) :
    ∀ B ∈ P, |(B.card : ℝ)-r| ≤ (((W.filter fun v => c v = i).card : ℝ)*H+2*E)/m := by
  intro B hB
  let X := W.filter fun v => c v = i
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hB' : (m : ℝ) ≤ B.card := by exact_mod_cast hmin B hB
  have hh := extracted_block_size_mul_error_le C.graphᶜ X ∅ P hdis
    (by simp) (by simpa using hcover) B hB r
  have hi := internal_error H r hprofile i
  have hE : ((extractedBlockEdits C.graphᶜ X ∅ P).card : ℝ) ≤ E := Nat.cast_le.mpr he
  apply (le_div_iff₀ hm').2
  have hmB := mul_le_mul_of_nonneg_right hB' (abs_nonneg ((B.card : ℝ)-r))
  linarith only [hh,hi,hE,hmB]

end LeeExtractionCaps

/-- Use the checked incidence budget to obtain the common retained set
on a linearly ordered finite vertex type. -/
theorem lee_common_extraction_from_slack [LinearOrder V] (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (ε : ℝ) (hε : 0 < ε) (hn : 0 < Fintype.card V)
    (hs : 2 * (D : ℝ) + 4 * (M : ℝ) - Fintype.card V ≤ ε^2*(Fintype.card V : ℝ)) :
    ∃ W : Finset V,
      (((univ : Finset V) \ W).card : ℝ) ≤ 1145*ε*(Fintype.card V : ℝ) ∧
      (∀ u ∈ W, ∀ i,
        |((retainedClosedMissing C c W u i).card : ℝ) - (D : ℝ)/4| ≤ 1146*ε*(Fintype.card V : ℝ)) ∧
      (∀ u ∈ W, ((rootedLeeViolations C c u).card : ℝ) ≤ ε*(Fintype.card V : ℝ)^2) ∧
      ∀ i, |((W.filter fun u => c u = i).card : ℝ) - (Fintype.card V : ℝ)/4| ≤
        1145*ε*(Fintype.card V : ℝ) + 70*(2*(D : ℝ)+4*(M : ℝ)-Fintype.card V) := by
  have hmax (i : Fin 4) : Fintype.card (ColourClass c i) ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  have hx := physical_lee_triple_counts_le C c hface D M (Fintype.card V) hclass hmax hD hM
  have hxQ : ((leeBadOneEdgeTriples C c).card : ℚ) ≤
      3*(Fintype.card V : ℚ)^2*(2*(D : ℚ)+4*(M : ℚ)-Fintype.card V) := by
    linarith only [hx,Nat.cast_nonneg (α := ℚ) (leeExtraForbiddenTriangles C c).card]
  have hxR : ((leeBadOneEdgeTriples C c).card : ℝ) ≤
      3*(Fintype.card V : ℝ)^2*(2*(D : ℝ)+4*(M : ℝ)-Fintype.card V) := by
    exact_mod_cast hxQ
  have he : (fun a b : V => LinearOrder.toDecidableEq a b) =
      (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  have hM' (u v : V) (huv : C.graph.Adj u v) :
      (@Complex.missing V _ (fun a b => Classical.propDecidable (a=b)) C u v).card ≤ M := by
    exact he ▸ hM u v huv
  obtain ⟨W,hw,hdeg,hroot,hsize⟩ :=
    lee_common_extraction_set C c hface D M hclass hD hM' ε hε hn hs hxR
  have hsEq : ((univ : Finset V) \ W) =
      @SDiff.sdiff (Finset V) (@Finset.instSDiff V (fun a b => Classical.propDecidable (a=b))) univ W :=
    congrArg (fun de => @SDiff.sdiff (Finset V) (@Finset.instSDiff V de) univ W) he
  exact ⟨W,by rwa [hsEq],hdeg,hroot,hsize⟩

/-- Pick the small-slack window uniformly in the original order.
Positive integer slack forces the order large enough for flooring. -/
theorem lee_extraction_window (η : ℝ) (hη : 0 < η) (extra : ℕ → ℝ)
    (hextra : ∀ Q, 0 ≤ extra Q) :
    ∃ (Q : ℕ) (δ : ℝ), 2 ≤ Q ∧ 0 < δ ∧
      ∀ n D M : ℕ,
        let s : ℝ := 2*(D : ℝ)+4*(M : ℝ)-n
        0 < s → s ≤ δ*n → η*n ≤ D →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε^2*n = s ∧ 4*Q ≤ n ∧ 32 ≤ D ∧ 64*n ≤ Q*D ∧
          ε * (((1146*Q + leeExtractionReserve Q * Q^2 : ℕ) : ℝ)) ≤ 1 ∧ ε*extra Q ≤ 1 := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (max (64/η) 2)
  have hQ₂ : (2 : ℝ) < Q := (le_max_right _ _).trans_lt hQ
  have hQn : 2 ≤ Q := by exact_mod_cast hQ₂.le
  have hQη : (64 : ℝ) ≤ (Q : ℝ)*η :=
    (div_le_iff₀ hη).mp ((le_max_left _ _).trans hQ.le)
  let A : ℝ := (1146*Q + leeExtractionReserve Q * Q^2 : ℕ)
  let K := 1+A+extra Q
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hK : 0 < K := by dsimp [K]; linarith only [hA,hextra Q]
  let u := min 1 (min (η/32) (1/K))
  have hu : 0 < u := lt_min (by norm_num) (lt_min (div_pos hη (by norm_num)) (one_div_pos.mpr hK))
  have hu1 : u ≤ 1 := min_le_left _ _
  have huη : u ≤ η/32 := (min_le_right _ _).trans (min_le_left _ _)
  have huK : u ≤ 1/K := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Q,u^2,hQn,sq_pos_of_pos hu,?_⟩
  intro n D M s hs hsδ hDn
  have hn : 0 < (n : ℝ) := by nlinarith only [hs,hsδ,Nat.cast_nonneg (α := ℝ) n,sq_nonneg u]
  have hs₁ : 1 ≤ s := by
    have hp : (n : ℝ) < 2*(D : ℝ)+4*(M : ℝ) := by dsimp [s] at hs; linarith only [hs]
    have hpN : n < 2*D+4*M := by exact_mod_cast hp
    have hh : (n : ℝ)+1 ≤ 2*(D : ℝ)+4*(M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hpN
    dsimp [s]
    linarith only [hh]
  have hu_sq : u^2 ≤ η/32 := (by nlinarith only [mul_le_mul_of_nonneg_right hu1 hu.le] : u^2 ≤ u).trans huη
  have hD : (32 : ℝ) ≤ D := by
    nlinarith only [hs₁,hsδ,mul_le_mul_of_nonneg_right hu_sq hn.le,hDn]
  have hDlarge : (64 : ℝ)*(n : ℝ) ≤ (Q : ℝ)*D := by
    nlinarith only [mul_le_mul_of_nonneg_right hQη hn.le,
      mul_le_mul_of_nonneg_left hDn (Nat.cast_nonneg (α := ℝ) Q)]
  let ε := Real.sqrt (s/n)
  have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hs hn)
  have hroot : ε^2 = s/n := Real.sq_sqrt (div_nonneg hs.le hn.le)
  have hεu : ε ≤ u := by
    have hs' := (div_le_iff₀ hn).2 hsδ
    exact (sq_le_sq₀ hε.le hu.le).mp (hroot.trans_le hs')
  have hmul : ε*K ≤ 1 := (mul_le_mul_of_nonneg_right (hεu.trans huK) hK.le).trans_eq
    (div_mul_cancel₀ _ hK.ne')
  have hAK : A ≤ K := by dsimp [K]; linarith only [hextra Q]
  have hXK : extra Q ≤ K := by dsimp [K]; linarith only [hA]
  have hε₁ := hεu.trans hu1
  have hsε : ε^2*n = s := by rw [hroot,div_mul_cancel₀ _ hn.ne']
  have hA4 : 4*(Q : ℝ) ≤ A := by
    dsimp [A]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) Q,
      show 0 ≤ (leeExtractionReserve Q : ℝ)*(Q : ℝ)^2 by positivity]
  have hε4 : ε*(4*(Q : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hA4.trans hAK) hε.le).trans hmul
  have hn4 : 4*(Q : ℝ) ≤ n := by
    have h1 : 1 ≤ ε*(n : ℝ) := by
      nlinarith only [hs₁,hsε,mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hε₁ hε.le) hn.le]
    nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 4*(Q : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hε4 hn.le]
  exact ⟨ε,hε,hε₁,hsε,by exact_mod_cast hn4,
    by exact_mod_cast hD,by exact_mod_cast hDlarge,
    (mul_le_mul_of_nonneg_left hAK hε.le).trans hmul,
    (mul_le_mul_of_nonneg_left hXK hε.le).trans hmul⟩

/-- Specialize the extraction hypotheses from positive original
slack. The retained class size errors use the same scale. -/
theorem lee_prepare_extraction_caps (η : ℝ) (hη : 0 < η) (extra : ℕ → ℝ)
    (hextra : ∀ Q, 0 ≤ extra Q) :
    ∃ (Q : ℕ) (δ : ℝ), 2 ≤ Q ∧ 0 < δ ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (C : Complex V) (c : V → Fin 4)
        (_hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
        (D M : ℕ) (_hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
        (_hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
        (_hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M),
        let n := Fintype.card V
        let s := 2*(D : ℝ)+4*(M : ℝ)-n
        0 < s → s ≤ δ*n → η*n ≤ D →
        ∃ (ε : ℝ) (W : Finset V),
          0 < ε ∧ ε ≤ 1 ∧ ε^2*n = s ∧ ε*extra Q ≤ 1 ∧ 4*Q ≤ n ∧
          (((univ : Finset V) \ W).card : ℝ) ≤ 1145*ε*n ∧
          LeeExtractionCaps C c W Q (D/16) ⌊ε*(n : ℝ)^2⌋₊ ∧
          (∀ v ∈ W, ∀ i, |((retainedClosedMissing C c W v i).card : ℝ)-(D : ℝ)/4| ≤ 1146*ε*n) ∧
          ∀ i, |((W.filter fun v => c v = i).card : ℝ)-(n : ℝ)/4| ≤ 1215*ε*n := by
  obtain ⟨Q,δ,hQ,hδ,hwin⟩ := lee_extraction_window η hη extra hextra
  refine ⟨Q,δ,hQ,hδ,?_⟩
  intro V _ _ C c hface D M hclass hD hM n s hs hδs hηD
  obtain ⟨ε,hε,hε₁,hsε,hn4,hD32,hDlarge,hsmall,hext⟩ := hwin n D M hs hδs hηD
  have hn : 0 < n := by omega
  obtain ⟨W,hdel,hdeg,hviol,hsize⟩ :=
    lee_common_extraction_from_slack C c hface D M hclass hD hM ε hε hn hsε.ge
  have hde : (fun a b : V => LinearOrder.toDecidableEq a b) =
      (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  have hd' :
      ((@SDiff.sdiff (Finset V) (@Finset.instSDiff V (fun a b => Classical.propDecidable (a=b))) univ W).card : ℝ)
        ≤ 1145*ε*n := by
    rw [← hde]
    exact hdel
  have hcaps := lee_caps_on_common_set C c W D Q ε hε.le hn hQ hD32 hDlarge hsmall hd' hdeg hviol
  refine ⟨ε,W,hε,hε₁,hsε,hext,hn4,hdel,hcaps,hdeg,fun i => (hsize i).trans ?_⟩
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε₁ hε.le)
    (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [hh,hsε]

private def zeroEditCoeff (Q : ℕ) : ℕ := Q*(1+Q)
private def positiveEditCoeff (Q : ℕ) : ℕ := Q+Q^2*(Q+1)
private def tripartiteEditCoeff (Q : ℕ) : ℕ := Q*(1+6*Q)*leeTripartiteStepCap Q 1
private def internalWidthCoeff (Q C : ℕ) : ℝ := Q*(1146+2*(C : ℝ))
private def tripartiteWidthCoeff (Q : ℕ) : ℝ := 1146+(Q : ℝ)*tripartiteEditCoeff Q
private def partnerWidthCoeff (Q : ℕ) : ℝ :=
  (Q : ℝ)*(2292+internalWidthCoeff Q (positiveEditCoeff Q)+(Q : ℝ)^2*(1+positiveEditCoeff Q))

/-- One coefficient dominates the widths of all four kinds of blocks. -/
def leeBlockWidthCoeff (Q : ℕ) : ℝ :=
  internalWidthCoeff Q (zeroEditCoeff Q) + internalWidthCoeff Q (positiveEditCoeff Q) +
    tripartiteWidthCoeff Q + partnerWidthCoeff Q

/-- The preliminary skeleton budget after adding the discarded-vertex
charge to the costs of the three block systems. -/
def leeExtractionEditCoeff (Q : ℕ) : ℝ :=
  4*((zeroEditCoeff Q : ℝ)+positiveEditCoeff Q) +
    tripartiteEditCoeff Q + 3*leeBlockWidthCoeff Q + 1145

/-- A sufficient separation guard for the internal, partner and
tripartite block counts. -/
def leeCountGuard (Q : ℕ) : ℝ := Q*((Q : ℝ)*leeBlockWidthCoeff Q+1215)

theorem leeBlockWidthCoeff_nonneg (Q : ℕ) : 0 ≤ leeBlockWidthCoeff Q := by
  simp only [leeBlockWidthCoeff,internalWidthCoeff,tripartiteWidthCoeff,partnerWidthCoeff]
  positivity

theorem leeExtractionEditCoeff_nonneg (Q : ℕ) : 0 ≤ leeExtractionEditCoeff Q := by
  unfold leeExtractionEditCoeff
  have := leeBlockWidthCoeff_nonneg Q
  positivity

theorem leeCountGuard_nonneg (Q : ℕ) : 0 ≤ leeCountGuard Q := by
  unfold leeCountGuard
  have := leeBlockWidthCoeff_nonneg Q
  positivity

private theorem width_coeff_comparisons (Q : ℕ) :
    internalWidthCoeff Q (zeroEditCoeff Q) ≤ leeBlockWidthCoeff Q ∧
    internalWidthCoeff Q (positiveEditCoeff Q) ≤ leeBlockWidthCoeff Q ∧
    tripartiteWidthCoeff Q ≤ leeBlockWidthCoeff Q ∧ partnerWidthCoeff Q ≤ leeBlockWidthCoeff Q := by
  have h₀ : 0 ≤ internalWidthCoeff Q (zeroEditCoeff Q) := by unfold internalWidthCoeff; positivity
  have h₁ : 0 ≤ internalWidthCoeff Q (positiveEditCoeff Q) := by unfold internalWidthCoeff; positivity
  have h₂ : 0 ≤ tripartiteWidthCoeff Q := by unfold tripartiteWidthCoeff; positivity
  have h₃ : 0 ≤ partnerWidthCoeff Q := by simp only [partnerWidthCoeff,internalWidthCoeff]; positivity
  unfold leeBlockWidthCoeff
  exact ⟨by linarith only [h₁,h₂,h₃],by linarith only [h₀,h₂,h₃],
    by linarith only [h₀,h₁,h₃],by linarith only [h₀,h₁,h₂]⟩

private theorem lee_width_divisors {n Q m L : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hm : 0 < m) (hscale : n ≤ Q*m) (hL : (L : ℝ) ≤ ε*(n : ℝ)^2) :
    (n : ℝ)/(m : ℝ) ≤ Q ∧ (L : ℝ)/(m : ℝ) ≤ (Q : ℝ)*(ε*n) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn : (n : ℝ) ≤ (Q : ℝ)*m := by exact_mod_cast hscale
  refine ⟨(div_le_iff₀ hm').2 hn,(div_le_iff₀ hm').2 ?_⟩
  have hh := mul_le_mul_of_nonneg_right hn (show 0 ≤ ε*(n : ℝ) by positivity)
  nlinarith only [hL,hh]

private theorem lee_internal_width_scaled (n Q m L X C : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hm : 0 < m) (hX : X ≤ n) (hscale : n ≤ Q*m) (hL : (L : ℝ) ≤ ε*(n : ℝ)^2) :
    ((X : ℝ)*(1146*ε*n)+2*((C*L : ℕ) : ℝ))/m ≤ (internalWidthCoeff Q C)*(ε*n) := by
  obtain ⟨h₁,h₂⟩ := lee_width_divisors hε hm hscale hL
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hX' : (X : ℝ)/m ≤ Q :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hX) hm'.le).trans h₁
  rw [Nat.cast_mul]
  have he : ((X : ℝ)*(1146*ε*n)+2*((C : ℝ)*L))/m =
      ((X : ℝ)/m)*(1146*ε*n)+2*(C : ℝ)*((L : ℝ)/m) := by ring
  rw [he]
  unfold internalWidthCoeff
  nlinarith only [mul_le_mul_of_nonneg_right hX' (show 0 ≤ 1146*ε*(n : ℝ) by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*(C : ℝ) by positivity)]

private theorem lee_partner_width_scaled (n Q m L U X : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hm : 0 < m) (hU : U ≤ n) (hX : X ≤ n) (hscale : n ≤ Q*m)
    (hL : (L : ℝ) ≤ ε*(n : ℝ)^2) :
    let H := 1146*ε*n
    let E := positiveEditCoeff Q * L
    let Z := ((X : ℝ)*H+2*E)/m
    let F := (U : ℝ)*(H+Z+2*((L : ℝ)+E)*Q/((m : ℝ)+m))
    ((X : ℝ)*H+F)/m ≤ (partnerWidthCoeff Q)*(ε*n) := by
  intro H E Z F
  obtain ⟨h₁,h₂⟩ := lee_width_divisors hε hm hscale hL
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hU' : (U : ℝ)/m ≤ Q := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hU) hm'.le).trans h₁
  have hX' : (X : ℝ)/m ≤ Q := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hX) hm'.le).trans h₁
  have hZ : Z ≤ (internalWidthCoeff Q (positiveEditCoeff Q))*(ε*n) :=
    lee_internal_width_scaled n Q m L X _ ε hε hm hX hscale hL
  have ht : 2*((L : ℝ)+E)*Q/((m : ℝ)+m) ≤ (Q : ℝ)^2*(1+positiveEditCoeff Q)*(ε*n) := by
    have he : 2*((L : ℝ)+E)*Q/((m : ℝ)+m) =
        (Q : ℝ)*(1+positiveEditCoeff Q)*((L : ℝ)/m) := by
      dsimp only [E]
      rw [Nat.cast_mul]
      field_simp [hm'.ne']
      ring
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (Q : ℝ)*(1+positiveEditCoeff Q) by positivity)]
  let T := H+Z+2*((L : ℝ)+E)*Q/((m : ℝ)+m)
  have hT : 0 ≤ T := by dsimp [T,Z,H]; positivity
  have hcap := mul_le_mul_of_nonneg_right hU' hT
  have hcap' := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hZ H) ht) (Nat.cast_nonneg (α := ℝ) Q)
  have he : ((X : ℝ)*H+F)/m = ((X : ℝ)/m)*H+((U : ℝ)/m)*T := by dsimp only [F,T]; ring
  rw [he]
  dsimp [T,H] at hcap hcap' ⊢
  unfold partnerWidthCoeff
  nlinarith only [hcap,hcap',mul_le_mul_of_nonneg_right hX' (show 0 ≤ H by dsimp [H]; positivity)]

private theorem lee_tripartite_width_scaled (n Q m L : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hm : 0 < m) (hscale : n ≤ Q*m) (hL : (L : ℝ) ≤ ε*(n : ℝ)^2) :
    1146*ε*n + (↑(Q*(1+6*Q)*leeTripartiteStepCap Q L) : ℝ)/m ≤
      tripartiteWidthCoeff Q*(ε*n) := by
  obtain ⟨_,h₂⟩ := lee_width_divisors hε hm hscale hL
  have he : Q*(1+6*Q)*leeTripartiteStepCap Q L = tripartiteEditCoeff Q*L := by
    unfold tripartiteEditCoeff leeTripartiteStepCap
    ring
  rw [he,Nat.cast_mul,mul_div_assoc]
  unfold tripartiteWidthCoeff
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (tripartiteEditCoeff Q))]

private theorem lee_width_separation {n Q m : ℕ} {ε r : ℝ}
    (hn : 0 < n) (hQ : 2 ≤ Q) (hscale : n ≤ Q*m)
    (hr : 4*(m : ℝ) ≤ r) (hguard : ε*leeCountGuard Q ≤ 1) :
    2*((Q : ℝ)*(leeBlockWidthCoeff Q*(ε*n)) + 1215*(ε*n)) < r := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hQ' : 0 < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hscale' : (n : ℝ) ≤ (Q : ℝ)*m := by exact_mod_cast hscale
  have hmul := mul_le_mul_of_nonneg_right hguard hn'.le
  unfold leeCountGuard at hmul
  apply (lt_of_mul_lt_mul_left _ hQ'.le)
  nlinarith only [hmul,hscale',mul_le_mul_of_nonneg_left hr hQ'.le,hn']

set_option maxHeartbeats 2500000 in
def LeeExtractedPartitions.partnerCell {c : V → Fin 4} {W : Finset V} {q : ℕ}
    (D : LeeExtractedPartitions c W q) (i : Fin 4) (B : Finset V) : Finset V :=
  W.filter fun u => c u = 0 ∧ D.partner i u = B

/-- All systems can be extracted on one retained set and aligned to
the tripartite count. Both the partner cells and the numbered blocks
have a uniform size bound. -/
theorem LeeExtractionCaps.aligned_partitions {C : Complex V} {c : V → Fin 4} {W : Finset V}
    {Q m L : ℕ} (h : LeeExtractionCaps C c W Q m L) (ε r : ℝ) (hε : 0 ≤ ε)
    (hn : 0 < Fintype.card V) (hr : 4*(m : ℝ) ≤ r) (hguard : ε*leeCountGuard Q ≤ 1)
    (hL : (L : ℝ) ≤ ε*(Fintype.card V : ℝ)^2)
    (hprofile : ∀ u ∈ W, ∀ j, |((retainedClosedMissing C c W u j).card : ℝ)-r| ≤ 1146*ε*Fintype.card V)
    (hclass : ∀ i, |((W.filter fun v => c v = i).card : ℝ)-(Fintype.card V : ℝ)/4| ≤
      1215*ε*Fintype.card V) :
    let n := Fintype.card V
    let w := leeBlockWidthCoeff Q*(ε*n)
    ∃ (q : ℕ) (D : LeeExtractedPartitions c W q), 0 < q ∧ q ≤ Q ∧
      (∀ i, ∀ B ∈ D.internal i, B.Nonempty ∧ |(B.card : ℝ)-r| ≤ w) ∧
      (∀ i ≠ 0, ∀ B ∈ D.internal i,
        (D.partnerCell i B).Nonempty ∧ |((D.partnerCell i B).card : ℝ)-r| ≤ w) ∧
      (∀ i ≠ 0, ∀ j < q, |(((W.filter fun v => c v = i).filter
        fun v => D.positive i v = some j).card : ℝ)-r| ≤ w) ∧
      |(q : ℝ)*r-(n : ℝ)/4| ≤ (Q : ℝ)*w+1215*(ε*n) ∧
      (D.extractionEditBudget C.graph : ℝ) ≤
        (leeExtractionEditCoeff Q-1145)*ε*n^2 + ((univ \ W).card : ℝ)*n := by
  intro n w
  let X (i : Fin 4) := W.filter fun v => c v = i
  let H := 1146*ε*(n : ℝ)
  have hx (i : Fin 4) : (X i).card ≤ n := card_le_univ _
  have hScaleNonneg : 0 ≤ ε*(n : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
  have hw : 0 ≤ w := mul_nonneg (leeBlockWidthCoeff_nonneg Q) hScaleNonneg
  obtain ⟨hw0,hwp,hwt,hwz⟩ := width_coeff_comparisons Q
  obtain ⟨P0,hdis0,hcov0,hmin0,hc0,he0⟩ := h.zero_partition
  let Pos := {i : Fin 4 // i ≠ 0}
  choose P partner hp using fun i : Pos => h.positive_coupling i.val i.property H r hprofile
  let I (i : Fin 4) := if hi : i ≠ 0 then P ⟨i,hi⟩ else P0
  let Z (i : Fin 4) := if hi : i ≠ 0 then partner ⟨i,hi⟩ else fun _ => ∅
  have hdis (i : Fin 4) : (I i : Set (Finset V)).PairwiseDisjoint id := by
    by_cases hi : i = 0
    · simpa [I,hi] using hdis0
    · simpa [I,hi] using (hp ⟨i,hi⟩).1
  have hcov (i : Fin 4) : (I i).biUnion id = X i := by
    by_cases hi : i = 0
    · simpa [I,X,hi] using hcov0
    · simpa [I,X,hi] using (hp ⟨i,hi⟩).2.1
  have hcount (i : Fin 4) : (I i).card ≤ Q := by
    by_cases hi : i = 0
    · have hh := hc0.trans ((hx 0).trans h.scale)
      simpa [I,hi] using Nat.le_of_mul_le_mul_right hh h.min_pos
    · simpa [I,hi] using (hp ⟨i,hi⟩).2.2.1
  have hinternal (i : Fin 4) (B : Finset V) (hB : B ∈ I i) : |(B.card : ℝ)-r| ≤ w := by
    by_cases hi : i = 0
    · subst i
      have hb₀ : B ∈ P0 := by simpa [I] using hB
      have hb := internal_block_width 0 r H hprofile P0 (zeroEditCoeff Q*L) h.min_pos
        hdis0 hcov0 hmin0 he0 B hb₀
      exact (hb.trans (lee_internal_width_scaled n Q m L (X 0).card (zeroEditCoeff Q)
        ε hε h.min_pos (hx 0) h.scale hL)).trans (mul_le_mul_of_nonneg_right hw0 hScaleNonneg)
    · have hb₀ : B ∈ P ⟨i,hi⟩ := by simpa [I,hi] using hB
      have hb := ((hp ⟨i,hi⟩).2.2.2.1 B hb₀).2
      exact (hb.trans (lee_internal_width_scaled n Q m L (X i).card (positiveEditCoeff Q)
        ε hε h.min_pos (hx i) h.scale hL)).trans (mul_le_mul_of_nonneg_right hwp hScaleNonneg)
  have hpartner (i : Fin 4) (hi : i ≠ 0) (u : V) (hu : u ∈ X 0) : Z i u ∈ I i := by
    simpa [Z,I,hi] using (hp ⟨i,hi⟩).2.2.2.2.1 u hu
  have hpartner_size (i : Fin 4) (hi : i ≠ 0) (B : Finset V) (hB : B ∈ I i) :
      |((W.filter fun u => c u = 0 ∧ Z i u = B).card : ℝ)-r| ≤ w := by
    have hb : B ∈ P ⟨i,hi⟩ := by simpa [I,hi] using hB
    have hh := (hp ⟨i,hi⟩).2.2.2.2.2.2.2 B hb
    have hbd := lee_partner_width_scaled n Q m L (X 0).card (X i).card ε hε
      h.min_pos (hx 0) (hx i) h.scale hL
    simpa only [X,Z,dite_eq_left hi,filter_filter] using (hh.trans hbd).trans
      (mul_le_mul_of_nonneg_right hwz hScaleNonneg)
  obtain ⟨q,a,b,d,hq,hqQ,ha,hb,hd,hA,hB,hT,he⟩ := h.tripartite_reattached
  have hdegree (i j : Fin 4) (hij : i ≠ j) (u : V) (hu : u ∈ X i) :
      |((neighborhoodIn C.graphᶜ (X j) u).card : ℝ)-r| ≤ H := by
    obtain ⟨hw,hcu⟩ := mem_filter.mp hu
    rw [← retainedClosedMissing_cross C c W u j (fun e => hij (hcu.symm.trans e))]
    exact hprofile _ hw _
  have htrip := completed_tripartite_block_sizes C.graphᶜ (X 1) (X 2) (X 3) a b d q m _
    h.min_pos ha hb hA hB he r H (hdegree 1 2 (by decide)) (hdegree 1 3 (by decide))
    (hdegree 2 1 (by decide))
  have htripBound :
      H + (↑(Q*(1+6*Q)*leeTripartiteStepCap Q L) : ℝ)/m ≤ w :=
    (lee_tripartite_width_scaled n Q m L ε hε h.min_pos h.scale hL).trans
      (mul_le_mul_of_nonneg_right hwt hScaleNonneg)
  have htrip₁ (j : ℕ) (hj : j < q) : |(((X 1).filter fun u => a u = some j).card : ℝ)-r| ≤ w :=
    (htrip j hj).1.trans htripBound
  have hsep : 2*((Q : ℝ)*w+1215*(ε*n)) < r :=
    lee_width_separation hn h.q_pos h.scale hr hguard
  have hclasses (i : Fin 4) : |((X i).card : ℝ)-(n : ℝ)/4| ≤ 1215*(ε*n) := by
    have hh := hclass i
    linarith only [hh]
  have hsep' (i : Fin 4) : ((I i).card : ℝ)*w+1215*(ε*n)+((q : ℝ)*w+1215*(ε*n)) < r := by
    have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcount i)) hw
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqQ) hw
    linarith only [h₁,h₂,hsep]
  obtain ⟨halt,hqErr⟩ := lee_assembly_common_block_count X I a q m n r
    (lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 4) (Nat.cast_pos.mpr h.min_pos)) hr)
    (fun _ => 1215*(ε*n)) (fun _ => w) w hclasses hdis hcov hinternal ha hA htrip₁ hsep'
  let labels : Fin 4 → V → Option ℕ := ![fun _ => none,a,b,d]
  have hl (i : Fin 4) (hi : i ≠ 0) : validTripartiteLabels (X i) (labels i) q 0 := by
    have weaken (Y : Finset V) (f : V → Option ℕ) (hf : validTripartiteLabels Y f q m) :
        validTripartiteLabels Y f q 0 := ⟨hf.1,fun _ _ => Nat.zero_le _⟩
    fin_cases i
    · exact (hi rfl).elim
    · exact weaken _ _ ha
    · exact weaken _ _ hb
    · exact weaken _ _ hd
  have hdone (i : Fin 4) (hi : i ≠ 0) : tripartiteRemainder (X i) (labels i) = ∅ := by
    fin_cases i
    · exact (hi rfl).elim
    · exact hA
    · exact hB
    · exact hT
  let D : LeeExtractedPartitions c W q := ⟨I,hdis,hcov,halt,Z,hpartner,labels,hl,hdone⟩
  have hPosR : 0 ≤ r := (by positivity : 0 ≤ 4*(m : ℝ)).trans hr
  have hwlt : w < r := by
    have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast h.q_pos
    have hh := mul_le_mul_of_nonneg_right hQ' hw
    linarith only [hh,hsep,hw,hScaleNonneg]
  refine ⟨q,D,hq,hqQ,?_,?_,?_,hqErr.trans ?_,?_⟩
  · intro i B hB
    have hh := hinternal i B hB
    refine ⟨?_,hh⟩
    by_contra hnon
    have he := not_nonempty_iff_eq_empty.mp hnon
    rw [he,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg hPosR] at hh
    exact (not_le_of_gt hwlt) hh
  · intro i hi B hB
    have hh := hpartner_size i hi B hB
    refine ⟨?_,hh⟩
    by_contra hnon
    have he := not_nonempty_iff_eq_empty.mp hnon
    change (W.filter fun u => c u = 0 ∧ Z i u = B) = ∅ at he
    rw [he,card_empty,Nat.cast_zero,zero_sub,abs_neg] at hh
    rw [abs_of_nonneg hPosR] at hh
    exact (not_le_of_gt hwlt) hh
  · intro i hi j hj
    fin_cases i
    · exact (hi rfl).elim
    · exact htrip₁ j hj
    · exact (htrip j hj).2.1.trans htripBound
    · exact (htrip j hj).2.2.trans htripBound
  · exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqQ) hw) _
  · let A₀ := ∑ i : Fin 4, (extractedBlockEdits C.graphᶜ (X i) ∅ (I i)).card
    let A₁ := ∑ i ∈ (univ : Finset (Fin 4)).filter (fun i => i ≠ 0),
      (bipartiteRowEdits C.graphᶜ (X 0) (X i) (Z i)).card
    let A₂ := tripartiteEditCount C.graphᶜ (X 1) (X 2) (X 3) a b d
    have hc₀ (i : Fin 4) : (extractedBlockEdits C.graphᶜ (X i) ∅ (I i)).card ≤
        (zeroEditCoeff Q+positiveEditCoeff Q)*L := by
      by_cases hi : i = 0
      · subst i
        have hh : zeroEditCoeff Q*L ≤ (zeroEditCoeff Q+positiveEditCoeff Q)*L :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        simpa only [I,dite_eq_right (not_not_intro rfl)] using he0.trans hh
      · have hh : positiveEditCoeff Q*L ≤ (zeroEditCoeff Q+positiveEditCoeff Q)*L :=
          Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
        simpa only [I,dite_eq_left hi] using (hp ⟨i,hi⟩).2.2.2.2.2.1.trans hh
    have hA₀ : (A₀ : ℝ) ≤ 4*((zeroEditCoeff Q : ℝ)+positiveEditCoeff Q)*(L : ℝ) := by
      have hh : A₀ ≤ 4*((zeroEditCoeff Q+positiveEditCoeff Q)*L) := by
        calc
          _ ≤ ∑ _i : Fin 4, (zeroEditCoeff Q+positiveEditCoeff Q)*L := sum_le_sum fun i _ => hc₀ i
          _ = _ := by simp
      have hh' : (A₀ : ℝ) ≤ ((4*((zeroEditCoeff Q+positiveEditCoeff Q)*L) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hh
      push_cast at hh'
      simpa only [mul_assoc] using hh'
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast (h.class_size 0).trans (hx 0)
    have hc₁ (i : Fin 4) (hi : i ≠ 0) :
        ((bipartiteRowEdits C.graphᶜ (X 0) (X i) (Z i)).card : ℝ) ≤ w*n := by
      let E := positiveEditCoeff Q * L
      let z := (((X i).card : ℝ)*H+2*E)/m
      let F := ((X 0).card : ℝ)*(H+z+2*((L : ℝ)+E)*Q/((m : ℝ)+m))
      have hedit : ((bipartiteRowEdits C.graphᶜ (X 0) (X i) (Z i)).card : ℝ) ≤ F := by
        simpa only [Z,dite_eq_left hi,F,z,E,positiveEditCoeff,X] using (hp ⟨i,hi⟩).2.2.2.2.2.2.1
      have hwidth : (((X i).card : ℝ)*H+F)/m ≤ w :=
        (lee_partner_width_scaled n Q m L (X 0).card (X i).card ε hε
          h.min_pos (hx 0) (hx i) h.scale hL).trans (mul_le_mul_of_nonneg_right hwz hScaleNonneg)
      have hmul := (div_le_iff₀ (Nat.cast_pos.mpr h.min_pos)).mp hwidth
      have hprod : 0 ≤ ((X i).card : ℝ)*H := by dsimp [H]; positivity
      linarith only [hedit,hmul,hprod,mul_le_mul_of_nonneg_left hmn hw]
    have hA₁ : (A₁ : ℝ) ≤ 3*w*n := by
      have hthree : ((univ : Finset (Fin 4)).filter fun i => i ≠ 0).card = 3 := by decide
      dsimp [A₁]
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ _i ∈ (univ : Finset (Fin 4)).filter (fun i => i ≠ 0), w*n :=
          sum_le_sum fun i hi => hc₁ i (mem_filter.mp hi).2
        _ = _ := by simp [nsmul_eq_mul,hthree,mul_assoc]
    have hA₂ : (A₂ : ℝ) ≤ (tripartiteEditCoeff Q : ℝ)*L := by
      have hh : Q*(1+6*Q)*leeTripartiteStepCap Q L = tripartiteEditCoeff Q*L := by
        unfold tripartiteEditCoeff leeTripartiteStepCap
        ring
      exact_mod_cast he.trans_eq hh
    have hbudget : D.extractionEditBudget C.graph =
        A₀+A₁+A₂+((univ : Finset V) \ W).card*n := rfl
    rw [hbudget]
    push_cast
    have hL' := mul_le_mul_of_nonneg_left hL
      (show 0 ≤ 4*((zeroEditCoeff Q : ℝ)+positiveEditCoeff Q)+tripartiteEditCoeff Q by positivity)
    dsimp only [w] at hA₁ ⊢
    unfold leeExtractionEditCoeff
    nlinarith only [hA₀,hA₁,hA₂,hL']

/-- Positive-slack endpoint for the extraction gate. The three systems
are extracted and aligned on one retained set, with room to round the
order to a positive multiple of four times their common count. -/
theorem lee_aligned_extractions_from_slack (η : ℝ) (hη : 0 < η) :
    ∃ (Q : ℕ) (δ : ℝ), 2 ≤ Q ∧ 0 < δ ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (C : Complex V) (c : V → Fin 4)
        (_hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
        (D M : ℕ) (_hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
        (_hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
        (_hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M),
        let n := Fintype.card V
        let s := 2*(D : ℝ)+4*(M : ℝ)-n
        0 < s → s ≤ δ*n → η*n ≤ D →
        ∃ (ε : ℝ) (W : Finset V) (q : ℕ) (P : LeeExtractedPartitions c W q),
          let w := leeBlockWidthCoeff Q*(ε*n)
          0 < ε ∧ ε ≤ 1 ∧ ε^2*n = s ∧ 0 < q ∧ q ≤ Q ∧ 4*q ≤ n ∧
          (((univ : Finset V) \ W).card : ℝ) ≤ 1145*ε*n ∧
          (∀ i, |((W.filter fun v => c v = i).card : ℝ)-(n : ℝ)/4| ≤ 1215*ε*n) ∧
          (∀ i, ∀ B ∈ P.internal i, B.Nonempty ∧ |(B.card : ℝ)-(D : ℝ)/4| ≤ w) ∧
          (∀ i ≠ 0, ∀ B ∈ P.internal i,
            (P.partnerCell i B).Nonempty ∧ |((P.partnerCell i B).card : ℝ)-(D : ℝ)/4| ≤ w) ∧
          (∀ i ≠ 0, ∀ j < q, |(((W.filter fun v => c v = i).filter
            fun v => P.positive i v = some j).card : ℝ)-(D : ℝ)/4| ≤ w) ∧
          |(q : ℝ)*((D : ℝ)/4)-(n : ℝ)/4| ≤ (Q : ℝ)*w+1215*(ε*n) ∧
          (P.extractionEditBudget C.graph : ℝ) ≤ leeExtractionEditCoeff Q*ε*n^2 := by
  obtain ⟨Q,δ,hQ,hδ,hprep⟩ := lee_prepare_extraction_caps η hη leeCountGuard leeCountGuard_nonneg
  refine ⟨Q,δ,hQ,hδ,?_⟩
  intro V _ _ C c hface D M hclass hD hM n s hs hsδ hηD
  obtain ⟨ε,W,hε,hε₁,hes,hguard,hn4,hdel,hcap,hprofile,hsize⟩ :=
    hprep V C c hface D M hclass hD hM hs hsδ hηD
  have hn : 0 < n := by omega
  have hr : 4*((D/16 : ℕ) : ℝ) ≤ (D : ℝ)/4 := by
    have hh : 16*(D/16) ≤ D := by omega
    have he : (16 : ℝ)*((D/16 : ℕ) : ℝ) ≤ D := by exact_mod_cast hh
    linarith only [he]
  have hL : (⌊ε*(n : ℝ)^2⌋₊ : ℝ) ≤ ε*(n : ℝ)^2 := Nat.floor_le (by positivity)
  obtain ⟨q,P,hq,hqQ,hI,hZ,hT,herr,hbudget⟩ :=
    hcap.aligned_partitions ε ((D : ℝ)/4) hε.le hn hr hguard hL hprofile hsize
  have hde : (fun a b : V => LinearOrder.toDecidableEq a b) =
      (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  have hd' :
      ((@SDiff.sdiff (Finset V) (@Finset.instSDiff V (fun a b => Classical.propDecidable (a=b))) univ W).card : ℝ)
        ≤ 1145*ε*n := by
    rw [← hde]
    exact hdel
  refine ⟨ε,W,q,P,hε,hε₁,hes,hq,hqQ,(Nat.mul_le_mul_left _ hqQ).trans hn4,hdel,hsize,hI,hZ,hT,herr,?_⟩
  nlinarith only [hbudget,mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) n)]

/-- The zero-slack branch supplies exact degrees and balanced classes
on the original vertex set, with no rooted violations. -/
theorem lee_zero_slack_extraction_inputs [LinearOrder V] (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (D M : ℕ) (hclass : ∀ i, 4 * D + 1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V - (C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (hs : 2*(D : ℝ)+4*(M : ℝ)-(Fintype.card V : ℝ) = 0) :
    (∀ i, (Fintype.card (ColourClass c i) : ℝ) = (Fintype.card V : ℝ)/4) ∧
      (∀ u i, (leeMissingCount C c u i : ℝ) = (D : ℝ)/4) ∧
      ∀ u, (rootedLeeViolations C c u).card = 0 := by
  have he : (fun a b : V => LinearOrder.toDecidableEq a b) =
      (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  have hM' (u v : V) (huv : C.graph.Adj u v) :
      (@Complex.missing V _ (fun a b => Classical.propDecidable (a=b)) C u v).card ≤ M :=
    he ▸ hM u v huv
  obtain ⟨_,hsize,_,hprofile⟩ := lee_simultaneous_degree_profile C c hface D M hclass hD hM'
  have hs' : 2*(D : ℚ)+4*(M : ℚ)-(Fintype.card V : ℚ) = 0 := by exact_mod_cast hs
  have hb := physical_lee_triple_counts_le C c hface D M (Fintype.card V) hclass
    (fun i => Fintype.card_subtype_le _) hD hM
  rw [hs',mul_zero] at hb
  have hX : (leeBadOneEdgeTriples C c).card = 0 := by
    have hh : ((leeBadOneEdgeTriples C c).card : ℚ) ≤ 0 := by
      linarith only [hb,Nat.cast_nonneg (α := ℚ) (leeExtraForbiddenTriangles C c).card]
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hh)
  refine ⟨?_,?_,?_⟩
  · intro i
    have hh := hsize i
    change |(Fintype.card (ColourClass c i) : ℝ)-(Fintype.card V : ℝ)/4| ≤
      70*(2*(D : ℝ)+4*(M : ℝ)-Fintype.card V) at hh
    rw [hs,mul_zero] at hh
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  · intro u i
    change (∑ v : V, ∑ j : Fin 4, |(leeMissingCount C c v j : ℝ)-(D : ℝ)/4|) ≤
      1136*(Fintype.card V : ℝ)*(2*(D : ℝ)+4*(M : ℝ)-Fintype.card V) at hprofile
    rw [hs,mul_zero] at hprofile
    have hrow : (∑ j : Fin 4, |(leeMissingCount C c u j : ℝ)-(D : ℝ)/4|) ≤ 0 :=
      (single_le_sum (fun v _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ u)).trans hprofile
    have hh : |(leeMissingCount C c u i : ℝ)-(D : ℝ)/4| ≤ 0 :=
      (single_le_sum (fun j _ => abs_nonneg _) (mem_univ i)).trans hrow
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  · intro u
    apply Nat.eq_zero_of_le_zero
    rw [← hX]
    let _ : DecidableEq V := fun a b => Classical.propDecidable (a=b)
    exact card_filter_le _ _
#print axioms lee_common_extraction_set
#print axioms lee_tripartite_parameter_choice
#print axioms lee_positive_parameter_start
#print axioms lee_extraction_scales
#print axioms lee_caps_on_common_set
#print axioms LeeExtractionCaps.zero_partition
#print axioms LeeExtractionCaps.positive_coupling
#print axioms LeeExtractionCaps.tripartite_extraction
#print axioms LeeExtractionCaps.tripartite_reattached
#print axioms LeeExtractionCaps.internal_block_width
#print axioms lee_common_extraction_from_slack
#print axioms lee_extraction_window
#print axioms lee_prepare_extraction_caps
#print axioms LeeExtractionCaps.aligned_partitions
#print axioms lee_aligned_extractions_from_slack
#print axioms lee_zero_slack_extraction_inputs

end
end DLP.PaperC
