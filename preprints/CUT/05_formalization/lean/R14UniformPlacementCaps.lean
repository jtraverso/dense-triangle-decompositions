module

public import R14BankPairBudget

@[expose] public section

namespace DLP.Round14
open IntegralAudit

set_option maxRecDepth 2048 in
/-- A common auxiliary-vertex cap and exclusion budget for all four
placements in R14 §7. The catalogue has at most M*n*D entries and
at most M*D root occurrences at any vertex. -/
theorem catalogue_cap_parameters (M C : ℕ) (hC : 0 < C) :
    ∃ L N : ℕ, 0 < L ∧ ∀ (n D w m h : ℕ),
      N ≤ n → 1 ≤ D → L*D ≤ n → w ≤ M*n*D → m ≤ w →
      ∃ K B : ℕ, 0 < K ∧
        72*w ≤ K*B ∧ 360*bankLength m h ≤ K*B ∧
        let dc := D+45*(M*D+K)
        let df := dc+3*K
        (B : ℝ)+D+45*(M*D+K)+36 ≤ 2*((n : ℝ)/C) ∧
        (B : ℝ)+dc+3*K ≤ 2*((n : ℝ)/C) ∧
        (B : ℝ)+df+60*(3*df+6*df+K)+54 ≤ 2*((n : ℝ)/C) ∧
        C*(df+60*(3*df+6*df+K)) ≤ L*D := by
  let k := 720*(M+2)*C
  let a := 1+45*(M+k)+3*k
  let b := a+60*(3*a+6*a+k)
  refine ⟨C*(b+90),2*C,by positivity,?_⟩
  intro n D w m h hn hD hND hw hm
  let K := k*D
  let B := n/C
  have hB : n ≤ 2*C*B := by
    have hr := Nat.mod_lt n hC
    have hs := Nat.mod_add_div n C
    change n % C + C*B = n at hs
    have hb : n ≤ 2*(C*B) := by omega
    simpa only [Nat.mul_assoc] using hb
  have hnD : 1 ≤ n*D := Nat.mul_pos (by omega) hD
  have hlen : bankLength m h ≤ (M+2)*(n*D) := by
    have hlen : bankLength m h ≤ m+2 := by dsimp [bankLength]; omega
    calc
      _ ≤ m+2 := hlen
      _ ≤ M*n*D + 2*(n*D) := Nat.add_le_add (hm.trans hw) (by omega)
      _ = _ := by ring
  have hcap : 360*((M+2)*(n*D)) ≤ K*B := by
    calc
      _ = (360*(M+2))*D*n := by ring
      _ ≤ (360*(M+2))*D*(2*C*B) := Nat.mul_le_mul_left _ hB
      _ = _ := by dsimp [K,k]; ring
  have hw' : w ≤ (M+2)*(n*D) := by
    calc
      _ ≤ M*n*D := hw
      _ = M*(n*D) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  refine ⟨K,B,by dsimp [K,k]; positivity,?_,(Nat.mul_le_mul_left 360 hlen).trans hcap,?_⟩
  · exact (Nat.mul_le_mul_right w (by decide : 72 ≤ 360)).trans
      ((Nat.mul_le_mul_left 360 hw').trans hcap)
  let dc := D+45*(M*D+K)
  let df := dc+3*K
  change (B : ℝ)+D+45*(M*D+K)+36 ≤ 2*((n : ℝ)/C) ∧
    (B : ℝ)+dc+3*K ≤ 2*((n : ℝ)/C) ∧
    (B : ℝ)+df+60*(3*df+6*df+K)+54 ≤ 2*((n : ℝ)/C) ∧
    C*(df+60*(3*df+6*df+K)) ≤ (C*(b+90))*D
  have hdf : df = a*D := by dsimp [df,dc,K,a]; ring
  have hfinal : df+60*(3*df+6*df+K) = b*D := by rw [hdf]; dsimp [K,b]; ring
  have hc' : (0 : ℝ) < C := by exact_mod_cast hC
  have hdiv : (B : ℝ) ≤ (n : ℝ)/C := by
    have hb : B*C ≤ n := Nat.div_mul_le_self _ _
    exact (le_div_iff₀ hc').mpr (by exact_mod_cast hb)
  have half : ((b+90)*D : ℝ) ≤ (n : ℝ)/C := by
    apply (le_div_iff₀ hc').mpr
    have hND' : (b+90)*D*C ≤ n := by
      calc
        _ = C*(b+90)*D := by ring
        _ ≤ _ := hND
    exact_mod_cast hND'
  have hfinal' : (df : ℝ)+60*(3*df+6*df+K) = b*D := by exact_mod_cast hfinal
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdc : (dc : ℝ) = (D : ℝ)+45*(M*D+K) := by simp [dc]
  have hdf' : (df : ℝ) = (dc : ℝ)+3*K := by simp [df]
  have hcommon : (B : ℝ)+(b : ℝ)*D+90 ≤ 2*((n : ℝ)/C) := by
    rw [add_mul] at half
    linarith only [hdiv,half,hD']
  have hk₀ : (0 : ℝ) ≤ 3*(K : ℝ) := by positivity
  have hx₀ : (0 : ℝ) ≤ 60*(3*(df : ℝ)+6*df+K) := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hcommon,hfinal',hdc,hdf',hk₀,hx₀]
  · linarith only [hcommon,hfinal',hdf',hx₀]
  · linarith only [hcommon,hfinal']
  · rw [hfinal,Nat.mul_assoc]
    exact Nat.mul_le_mul_left C (Nat.mul_le_mul_right D (Nat.le_add_right b 90))

end DLP.Round14

#print axioms DLP.Round14.catalogue_cap_parameters
