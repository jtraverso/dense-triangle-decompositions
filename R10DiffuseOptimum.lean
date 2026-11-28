module

public import R10UniformGibbs

@[expose] public section

namespace DLP.R10
open Finset SimpleGraph ComplexIncidence OptimizedAnalytic

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

theorem unordered_edge_count_le_order_sq (C : Complex V) :
    (Fintype.card (UnorderedEdge C) : ℝ) ≤ C.order^2 := by
  have h₁ : Fintype.card (UnorderedEdge C) ≤ Fintype.card (Sym2 V) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have h₂ : Fintype.card (Sym2 V) ≤ Fintype.card (V × V) :=
    Fintype.card_le_of_surjective (fun ab => s(ab.1,ab.2)) (fun e => by
      induction e using Sym2.ind with
      | _ a b => exact ⟨(a,b),rfl⟩)
  have h := h₁.trans h₂
  rw [Fintype.card_prod] at h
  unfold Complex.order
  have h' : Fintype.card (UnorderedEdge C) ≤ (Fintype.card V)^2 := by
    simpa only [pow_two] using h
  exact_mod_cast h'

def globalPotentialFactor (σ : ℝ) : ℝ :=
  (40/σ^2)*((9/σ+1)*(Real.log (9/σ)+1)+1)

/-- The positive entropy optimizer is diffuse on the strict optimized DLP
domain, with explicit constants depending only on the density slack. -/
theorem exists_diffuse_gibbs_optimizer_with_potential_bound (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V)
    (hregion : d₁/alpha+d₂/beta ≤ 1-σ) :
    ∃ (x : Face C → ℝ) (p : UnorderedEdge C → ℝ),
      (∀ e, ∑ t, unorderedMatrix C e t*x t = 1) ∧
      (∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) →
        (∀ e, ∑ t, unorderedMatrix C e t*y t = 1) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) ∧
      (∀ t, Real.log (C.order*x t) = ∑ e, unorderedMatrix C e t*p e) ∧
      (∀ t, Real.exp (-6*uniformPotentialBound (9/σ) (globalPotentialFactor σ))/C.order ≤ x t ∧
        x t ≤ Real.exp (3*uniformPotentialBound (9/σ) (globalPotentialFactor σ))/C.order) ∧
      ∀ e, |p e| ≤ 2*uniformPotentialBound (9/σ) (globalPotentialFactor σ) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hn
  have hn' := C.order_pos u
  let n := C.order
  have hn₀ : n ≠ 0 := hn'.ne'
  let K : ℝ := 9/σ
  let L := globalPotentialFactor σ
  have hK : 1 ≤ K := (le_div_iff₀ hσ).mpr (by linarith)
  obtain ⟨x,p,hx,hxload,hmax,hg,_,hp⟩ :=
    exists_host_gibbs_budgets C hC h₁ h₂ hσ hσ1 hn hregion
  obtain ⟨w,_,_,hw,hl⟩ := Optimized.exists_diffuse_fractional_weights
    C hC h₁ h₂ hσ hσ1 hn hregion
  let seed (t : Face C) := n*w t.val
  let m (t : Face C) := n*x t
  have hs (t : Face C) : 1/K ≤ seed t ∧ seed t ≤ K := by
    obtain ⟨hlo,hhi⟩ := hw t.val t.property
    constructor
    · have hK' : K ≠ 0 := by linarith
      calc
        1/K = n/(K*n) := by
          apply (eq_div_iff (mul_ne_zero hK' hn₀)).mpr
          rw [← mul_assoc,div_mul_cancel₀ _ hK',one_mul]
        _ = n*(1/(K*n)) := by simp [div_eq_mul_inv]
        _ ≤ seed t := mul_le_mul_of_nonneg_left hlo hn'.le
    · change n*w t.val ≤ K
      rw [mul_comm]
      exact (le_div_iff₀ hn').mp hhi
  have hscale (y : Face C → ℝ)
      (hy : ∀ e, ∑ t, unorderedMatrix C e t*y t = 1) (e : UnorderedEdge C) :
      (∑ t, unorderedMatrix C e t*(n*y t)) = n := by
    calc
      _ = ∑ t, n*(unorderedMatrix C e t*y t) :=
        sum_congr rfl (fun t _ => mul_left_comm _ _ _)
      _ = n := by rw [← mul_sum,hy e,mul_one]
  have hwload : ∀ e, ∑ t, unorderedMatrix C e t*w t.val = 1 := by
    intro e
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ a b =>
      have hab := mem_edgeFinset.mp hj
      rw [unordered_load C (fun t => w t.val) ⟨(a,b),hab⟩,load_eq_sum_faces]
      exact hl a b hab
  have hp' : (∑ e, |p e|) ≤ L*n^2 := by
    let D := (K+1)*(Real.log K+1)+1
    have hD : 0 ≤ D := by
      dsimp [D]
      exact add_nonneg (mul_nonneg (by linarith) (by linarith [Real.log_nonneg hK])) (by norm_num)
    calc
      _ ≤ (120/(σ^2*n))*(D*(n*(Fintype.card (UnorderedEdge C) : ℝ)/3)) := hp
      _ = L*(Fintype.card (UnorderedEdge C) : ℝ) := by
        have hσ₀ := hσ.ne'
        dsimp only [L,globalPotentialFactor,D,K]
        field_simp [hn₀,hσ₀] <;> ring
      _ ≤ _ := by
        have hL : 0 ≤ L := by
          change 0 ≤ (40/σ^2)*D
          exact mul_nonneg (by positivity) hD
        exact mul_le_mul_of_nonneg_left (unordered_edge_count_le_order_sq C) hL
  have hc : d₁/alpha+d₂/beta ≤ 1 := hregion.trans (by linarith)
  obtain ⟨hpot,hbound⟩ := physical_gibbs_uniform C hC h₂ hc u seed m p hK hs
    (fun t => mul_pos hn' (hx t)) (hscale (fun t => w t.val) hwload)
    (hscale x hxload) hg hp'
  refine ⟨x,p,hxload,hmax,hg,?_,?_⟩
  · intro t
    obtain ⟨hlo,hhi⟩ := hbound t
    change Real.exp (-6*uniformPotentialBound K L) ≤ C.order*x t at hlo
    change C.order*x t ≤ Real.exp (3*uniformPotentialBound K L) at hhi
    exact ⟨(div_le_iff₀ hn').mpr (by simpa only [mul_comm] using hlo),
      (le_div_iff₀ hn').mpr (by simpa only [mul_comm] using hhi)⟩
  · intro e
    obtain ⟨hlo,hhi⟩ := hpot e
    change |p e| ≤ 2*uniformPotentialBound K L
    apply abs_le.mpr
    constructor <;> linarith only [hlo,hhi]

theorem exists_diffuse_gibbs_optimizer (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V)
    (hregion : d₁/alpha+d₂/beta ≤ 1-σ) :
    ∃ (x : Face C → ℝ) (p : UnorderedEdge C → ℝ),
      (∀ e, ∑ t, unorderedMatrix C e t*x t = 1) ∧
      (∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) →
        (∀ e, ∑ t, unorderedMatrix C e t*y t = 1) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) ∧
      (∀ t, Real.log (C.order*x t) = ∑ e, unorderedMatrix C e t*p e) ∧
      ∀ t, Real.exp (-6*uniformPotentialBound (9/σ) (globalPotentialFactor σ))/C.order ≤ x t ∧
        x t ≤ Real.exp (3*uniformPotentialBound (9/σ) (globalPotentialFactor σ))/C.order := by
  obtain ⟨x,p,hl,hm,hg,hb,_⟩ :=
    exists_diffuse_gibbs_optimizer_with_potential_bound C hC h₁ h₂ hσ hσ1 hn hregion
  exact ⟨x,p,hl,hm,hg,hb⟩

end
end DLP.R10

#print axioms DLP.R10.exists_diffuse_gibbs_optimizer
#print axioms DLP.R10.exists_diffuse_gibbs_optimizer_with_potential_bound
