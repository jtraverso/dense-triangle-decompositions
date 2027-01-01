import MixedGibbs
import PaperBUniformLower
import R11RefinedEdgeBridge
import Mathlib.Tactic

/- Paper D, local research development. Adapted from the author's DLP
   R10, R11, R16 and PaperBUniformLower (36942fd1), with MixedGibbs.
   All density statements use the sum of the two deficits or the larger
   Liu region. The conclusion explicitly names any remaining hypothesis. -/
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace DLP.PaperD
open Finset SimpleGraph TypedTriangle ComplexIncidence OptimizedAnalytic R10 Round8 Round11 Round14
  Round16 DLP.Published.Lee Filter Pseudorandom
open scoped Topology


section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pd_unordered_repair_scaled (C : Complex V) {d₁ d₂ σ δ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V)
    (hregion : 4*d₁+3*d₂ ≤ 1-4*σ)
    (z : UnorderedEdge C → ℝ) (hδ : 0 ≤ δ) (hz : ∀ e, |z e| ≤ δ) :
    ∃ w : Face C → ℝ,
      (∀ t, |w t| ≤ δ*(120/(σ^2*(Fintype.card V : ℝ)))) ∧
      ∀ e, (∑ t, unorderedMatrix C e t*w t) = z e := by
  rcases hδ.eq_or_lt with hzero | hpos
  · subst δ
    have hZ (e : UnorderedEdge C) : z e = 0 := abs_eq_zero.mp
      (le_antisymm (hz e) (abs_nonneg _))
    exact ⟨fun _ => 0,fun _ => by simp,fun e => by simp [hZ e]⟩
  let b (e : UnorderedEdge C) := z e/δ
  have hb (e) : |b e| ≤ 1 := by
    dsimp only [b]
    rw [abs_div,abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (by simpa only [one_mul] using hz e)
  obtain ⟨w,hw,hload⟩ :=
    mixed_unordered_signed_repair C hC h₁ h₂ hσ hσ1 hn hregion b hb
  refine ⟨fun t => δ*w t,fun t => ?_,fun e => ?_⟩
  · rw [abs_mul,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left (hw t) hpos.le
  · calc
      _ = ∑ t, δ*(unorderedMatrix C e t*w t) :=
        sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = z e := by
        rw [← mul_sum,hload e]
        change δ*(z e/δ) = z e
        rw [mul_comm,div_mul_cancel₀ _ hpos.ne']

/-- Correct a restricted diffuse seed with a known uniform load defect.
The bound on the defect is an input supplied by the deletion geometry. -/
theorem pd_repair_diffuse_load_defect (C : Complex V) {d₁ d₂ σ δ lo hi : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V)
    (hregion : 4*d₁+3*d₂ ≤ 1-4*σ)
    (r : Face C → ℝ) (hδ : 0 ≤ δ)
    (hdefect : ∀ e, |1-∑ t, unorderedMatrix C e t*r t| ≤ δ)
    (hr : ∀ t, lo ≤ r t ∧ r t ≤ hi) :
    let error := δ*(120/(σ^2*(Fintype.card V : ℝ)))
    ∃ ψ : Face C → ℝ, (∀ e, ∑ t, unorderedMatrix C e t*ψ t = 1) ∧
      (∀ t, |ψ t-r t| ≤ error) ∧ (∀ t, lo-error ≤ ψ t ∧ ψ t ≤ hi+error) := by
  dsimp only
  let z (e : UnorderedEdge C) := 1-∑ t, unorderedMatrix C e t*r t
  obtain ⟨w,hw,hload⟩ := pd_unordered_repair_scaled C hC h₁ h₂ hσ hσ1 hn hregion z hδ hdefect
  refine ⟨fun t => r t+w t,fun e => ?_,fun t => ?_,fun t => ?_⟩
  · simp only [mul_add,sum_add_distrib,hload,z]
    ring
  · simpa using hw t
  · obtain ⟨hl,hh⟩ := abs_le.mp (hw t)
    exact ⟨by linarith only [(hr t).1,hl],by linarith only [(hr t).2,hh]⟩
end

section
variable {V : Type*} [Fintype V]

theorem pd_sparse_deletion_repaired_seed (C J : Complex V) {d₁ d₂ σ dG dF K : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (_hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hK : 1 ≤ K)
    (hregion : 4*d₁+3*d₂ ≤ 1-4*σ) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (hdG : 0 ≤ dG) (hdF : 0 ≤ dF)
    (hN : ∀ u, (((C.nbrs u) \ (J.nbrs u)).card : ℝ) ≤ dG)
    (hM : ∀ u v, J.graph.Adj u v →
      ((((C.link u v) ∩ J.common u v) \ J.link u v).card : ℝ) ≤ dF)
    (hslack : dG/C.order + dF/C.order ≤ σ/2)
    (w : Face C → ℝ) (hw : ∀ t, 1/(K*C.order) ≤ w t ∧ w t ≤ K/C.order)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1) :
    let error := 480*K*(2*dG+dF)/(σ^2*C.order^2)
    ∃ ψ : Face J → ℝ, (∀ e, ∑ t, unorderedMatrix J e t*ψ t = 1) ∧
      (∀ t, |ψ t-restrictFaceWeights hF w t| ≤ error) ∧
      ∀ t, 1/(K*C.order)-error ≤ ψ t ∧ ψ t ≤ K/C.order+error := by
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp hn
  have hpos := C.order_pos u₀
  have hKpos : 0 < K := by linarith
  obtain ⟨hJ,hLoss⟩ := sparse_deletion_geometry C J u₀ hC hG hN hM
  have hregionJ : 4*(d₁+dG/C.order)+3*(d₂+dF/C.order) ≤ 1-4*(σ/2) := by
    linarith only [hslack,hregion,div_nonneg hdF hpos.le]
  let δ := (K/C.order)*(2*dG+dF)
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hdefect (e : UnorderedEdge J) :
      |1-∑ t, unorderedMatrix J e t*restrictFaceWeights hF w t| ≤ δ := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ u v =>
      have huv := mem_edgeFinset.mp hj
      exact deletion_load_defect C J hG hF w (by positivity)
        (fun t => ⟨(by positivity : 0 ≤ 1/(K*C.order)).trans (hw t).1,(hw t).2⟩)
        hload u v huv (hLoss u v huv)
  have hr (t : Face J) : 1/(K*C.order) ≤ restrictFaceWeights hF w t ∧
      restrictFaceWeights hF w t ≤ K/C.order := hw _
  obtain ⟨ψ,hψ,hclose,hb⟩ := pd_repair_diffuse_load_defect J hJ
    (by positivity : 0 ≤ d₁+dG/C.order) (by positivity : 0 ≤ d₂+dF/C.order)
    (half_pos hσ) (by linarith) hn hregionJ (restrictFaceWeights hF w) hδ hdefect hr
  have herr : δ*(120/((σ/2)^2*(Fintype.card V : ℝ))) =
      480*K*(2*dG+dF)/(σ^2*C.order^2) := by
    change ((K/C.order)*(2*dG+dF))*(120/((σ/2)^2*C.order)) = _
    field_simp [hpos.ne',hσ.ne']; ring
  dsimp only
  rw [← herr]
  exact ⟨ψ,hψ,hclose,hb⟩
end

section
variable {V : Type*} [Fintype V]

theorem pd_sparse_deletion_normalized_entropy_stability (C J : Complex V)
    {d₁ d₂ σ dG dF K P : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hK : 1 ≤ K) (hP : 0 ≤ P)
    (hregion : 4*d₁+3*d₂ ≤ 1-4*σ) (hG : J.graph ≤ C.graph)
    (hF : J.faces ⊆ C.faces) (hdG : 0 ≤ dG) (hdF : 0 ≤ dF)
    (hN : ∀ u, (((C.nbrs u) \ (J.nbrs u)).card : ℝ) ≤ dG)
    (hM : ∀ u v, J.graph.Adj u v →
      ((((C.link u v) ∩ J.common u v) \ J.link u v).card : ℝ) ≤ dF)
    (hslack : dG/C.order + dF/C.order ≤ σ/2)
    (hsmall : 480*K*(2*dG+dF)/(σ^2*C.order^2) < 1/(K*C.order))
    (w : Face C → ℝ) (p : UnorderedEdge C → ℝ)
    (hw : ∀ t, 1/(K*C.order) ≤ w t ∧ w t ≤ K/C.order)
    (hp : ∀ e, |p e| ≤ P)
    (hload : ∀ e, ∑ t, unorderedMatrix C e t*w t = 1)
    (hg : ∀ t, Real.log (C.order*w t) = ∑ e, unorderedMatrix C e t*p e)
    (y : Face J → ℝ) (hy : ∀ t, 0 < y t)
    (hyload : ∀ e, ∑ t, unorderedMatrix J e t*y t = 1)
    (hopt : ∀ ψ : Face J → ℝ, (∀ t, 0 ≤ ψ t) →
      (∀ e, ∑ t, unorderedMatrix J e t*ψ t = 1) →
      (∑ t, Real.negMulLog (ψ t)) ≤ ∑ t, Real.negMulLog (y t)) :
    |(∑ t, (Real.negMulLog (y t)-y t*Real.log C.order))-
        (∑ t, (Real.negMulLog (w t)-w t*Real.log C.order))| ≤
      ((P+2/3)/2+K/3+480*K/σ^2)*C.order*(2*dG+dF) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hn
  have horder := C.order_pos u
  have hKpos : 0 < K := by linarith
  let n := C.order
  let d := 2*dG+dF
  let δ := 480*K*d/(σ^2*n^2)
  let η := (K/n)*d
  let a := 1/(K*n)
  have hδ : 0 ≤ δ := by dsimp [δ,d]; positivity
  have hη : 0 ≤ η := by dsimp [η,d]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hn' : 0 < n := horder
  obtain ⟨_,hLoss⟩ := sparse_deletion_geometry C J u hC hG hN hM
  have hdef (e : UnorderedEdge J) :
      1-(∑ t, unorderedMatrix J e t*restrictFaceWeights hF w t) ≤ η := by
    rcases e with ⟨j,hj⟩
    induction j using Sym2.ind with
    | _ v z =>
      have hvz := mem_edgeFinset.mp hj
      exact (le_abs_self _).trans (deletion_load_defect C J hG hF w (by positivity)
        (fun t => ⟨ha.le.trans (hw t).1,(hw t).2⟩) hload v z hvz (hLoss v z hvz))
  obtain ⟨ψ,hψload,hrepair,hψb⟩ :=
    pd_sparse_deletion_repaired_seed C J hC h₁ h₂ hσ hσ1 hn hK hregion hG hF
      hdG hdF hN hM hslack w hw hload
  have hψ (t : Face J) : 0 < ψ t := by
    have hb := (hψb t).1
    linarith only [hb,hsmall]
  have hbound := physical_deletion_entropy_bound C J hG hF horder w p y ψ
    ha hδ hη (fun t => (hw t).1) hp hg hload hyload hψload hdef hy hψ
    (hopt ψ (fun t => (hψ t).le) hψload) hrepair
  let x := extendFaceWeights C J y
  have hx : (∑ t, (Real.negMulLog (x t)-x t*Real.log n)) =
      ∑ t : Face J, (Real.negMulLog (y t)-y t*Real.log n) := calc
    _ = ∑ t ∈ univ.filter (fun t : Face C => t.val ∈ J.faces),
        (Real.negMulLog (x t)-x t*Real.log n) := by
      rw [sum_filter]
      exact sum_congr rfl (fun t _ => by
        by_cases ht : t.val ∈ J.faces <;> simp [x,extendFaceWeights,ht,Real.negMulLog])
    _ = ∑ t : Face J, (Real.negMulLog (x ⟨t.val,hF t.property⟩)-
        x ⟨t.val,hF t.property⟩*Real.log n) :=
      sum_surviving_faces C J hF _
    _ = _ := sum_congr rfl (fun t _ => by simp [x,extendFaceWeights,t.property])
  let D := univ.filter (fun e : UnorderedEdge C => e.val ∉ J.graph.edgeFinset)
  have hquad : n^3*(δ^2/a) ≤ (480*K/σ^2)*n*d := by
    have hs : δ ≤ a := hsmall.le
    calc
      _ ≤ n^3*δ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_iff₀ ha).mpr
        rw [sq]
        exact mul_le_mul_of_nonneg_left hs hδ
      _ = _ := by
        dsimp only [δ]
        field_simp [hn'.ne',hσ.ne']
  dsimp only at hbound
  rw [← hx]
  refine hbound.trans ?_
  have hd : dG ≤ d := by dsimp [d]; linarith
  have hD := deleted_edge_rows_bound C J hN
  have hE := unordered_edge_count_le_order_sq C
  have hFcount : (Fintype.card (Face J) : ℝ) ≤ n^3 := face_count_le_order_cube J
  have hpot : (P+2/3)*(D.card : ℝ) ≤ (P+2/3)/2*n*d := calc
    _ ≤ (P+2/3)*(n*dG/2) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ (P+2/3)*(n*d/2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd hn'.le) (by norm_num)) (by positivity)
    _ = _ := by ring
  have hedge : (Fintype.card (UnorderedEdge C) : ℝ)*η/3 ≤ K/3*n*d := calc
    _ ≤ n^2*η/3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE hη) (by norm_num)
    _ = _ := by
      dsimp only [η]
      field_simp [hn'.ne']
  have hface := (mul_le_mul_of_nonneg_right hFcount (div_nonneg (sq_nonneg δ) ha.le)).trans hquad
  change (P+2/3)*(D.card : ℝ)+(Fintype.card (UnorderedEdge C) : ℝ)*η/3+
      (Fintype.card (Face J) : ℝ)*(δ^2/a) ≤ ((P+2/3)/2+K/3+480*K/σ^2)*n*d
  rw [add_mul,add_mul,add_mul,add_mul]
  linarith only [hpot,hedge,hface]
end

theorem select_mixed_sample {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 4*d₁+3*d₂ ≤ 1)
    (P : SimpleGraph V) [DecidableRel P.Adj] (d : ℕ) (hP : ∀ v, (P.neighborFinset v).card ≤ d)
    (p θ : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hbudget : 2*(C.order + C.order^2)*Real.exp (-(θ^2*C.order/8)) < 1) :
    ∃ X ⊆ C.graph.edgeFinset \ P.edgeFinset,
      (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ (p+θ)*C.order) ∧
      ∀ u v, C.graph.Adj u v → p^2*((1/2 : ℝ)*C.order - 2*d)-θ*C.order ≤
        ((C.link u v).filter (fun w => reserveSides u v w ⊆ X)).card := by
  let E := C.graph.edgeFinset \ P.edgeFinset
  let tests := C.graph.edgeFinset
  have hlabel (e : Sym2 V) : ∃ u v : V, s(u,v) = e := by
    induction e using Sym2.ind
    exact ⟨_,_,rfl⟩
  choose a b hab using hlabel
  let cand (e : Sym2 V) := C.link (a e) (b e) \ (P.neighborFinset (a e) ∪ P.neighborFinset (b e))
  have hadj (e : Sym2 V) (he : e ∈ tests) : C.graph.Adj (a e) (b e) := by
    rw [← hab e] at he
    exact mem_edgeFinset.mp he
  have hdeg (v : V) : (E.filter (fun e => v ∈ e)).card ≤ Fintype.card V := by
    refine (card_le_card (filter_subset_filter _ (sdiff_subset : E ⊆ tests))).trans ?_
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]
    exact card_le_univ _
  have hside (e : Sym2 V) (_ : e ∈ tests) (w : V) (hw : w ∈ cand e) :
      w ≠ a e ∧ w ≠ b e ∧ reserveSides (a e) (b e) w ⊆ E := by
    obtain ⟨hw,hwP⟩ := mem_sdiff.mp hw
    have ht := C.mem_link.mp hw
    have h := C.tri_adj ht
    have hn := C.tri_ne ht
    refine ⟨hn.2.1.symm,hn.2.2.symm,?_⟩
    intro f hf
    simp only [reserveSides,mem_insert,mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr h.2.1,fun hg => hwP
        (mem_union_left _ ((P.mem_neighborFinset _ _).mpr (mem_edgeFinset.mp hg)))⟩
    · exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr h.2.2,fun hg => hwP
        (mem_union_right _ ((P.mem_neighborFinset _ _).mpr (mem_edgeFinset.mp hg)))⟩
  have htests : tests.card ≤ (Fintype.card V)^2 := by
    let T := (univ : Finset (V × V)).image fun ab => s(ab.1,ab.2)
    have ht : tests ⊆ T := fun e _ => mem_image.mpr ⟨(a e,b e),mem_univ _,hab e⟩
    exact (card_le_card ht).trans (card_image_le.trans (by simp [Fintype.card_prod,pow_two]))
  have hb' : 2*((Fintype.card V : ℝ)+tests.card)*Real.exp (-(θ^2*Fintype.card V/8)) < 1 := by
    have ht : (tests.card : ℝ) ≤ C.order^2 := by unfold Complex.order; exact_mod_cast htests
    exact (mul_le_mul_of_nonneg_right (by change 2*(C.order + tests.card) ≤ _; linarith)
      (Real.exp_pos _).le).trans_lt hbudget
  obtain ⟨X,hX,hDX,hCX⟩ := select_sparse_reserve E tests cand a b hdeg (fun e he => (hadj e he).ne) hside
    p θ hp hp' hθ hθ' hb'
  refine ⟨X,hX,hDX,?_⟩
  intro u v huv
  let e := s(u,v)
  have he : e ∈ tests := mem_edgeFinset.mpr huv
  have hcoef : (1/2 : ℝ) ≤ 1-2*d₁-d₂ := by linarith
  have hlink := (mul_le_mul_of_nonneg_right hcoef C.order_nonneg).trans (C.link_card_lower hd (hadj e he))
  have hlose : ((P.neighborFinset (a e) ∪ P.neighborFinset (b e)).card : ℝ) ≤ 2*d := by
    exact_mod_cast ((card_union_le _ _).trans (by have ha := hP (a e); have hb := hP (b e); omega))
  have hcard : (1/2 : ℝ)*C.order-2*d ≤ (cand e).card := by
    have h := card_sdiff_lower (C.link (a e) (b e)) (P.neighborFinset (a e) ∪ P.neighborFinset (b e))
    change (C.link (a e) (b e)).card - ((P.neighborFinset (a e) ∪ P.neighborFinset (b e)).card : ℝ) ≤ (cand e).card at h
    linarith only [hlink,hlose,h]
  have hsub : ((cand e).filter (fun w => reserveSides (a e) (b e) w ⊆ X)) ⊆
      (C.link u v).filter (fun w => reserveSides u v w ⊆ X) := by
    intro w hw
    obtain ⟨hw,hXw⟩ := mem_filter.mp hw
    have hw' := (mem_sdiff.mp hw).1
    have h : s(a e,b e) = s(u,v) := hab e
    rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact mem_filter.mpr ⟨by simpa only [ha,hb] using hw',by simpa only [ha,hb] using hXw⟩
    · exact mem_filter.mpr ⟨by simpa only [ha,hb,C.link_comm v u] using hw',
        by simpa only [ha,hb,reserveSides,Finset.pair_comm] using hXw⟩
  have hh := mul_le_mul_of_nonneg_left hcard (sq_nonneg p)
  have hCX := hCX e he
  have ho : (Fintype.card V : ℝ) = C.order := rfl
  rw [ho] at hCX
  refine (show p^2*((1/2 : ℝ)*C.order-2*d)-θ*C.order ≤ _ from (sub_le_sub_right hh _).trans hCX).trans ?_
  exact_mod_cast card_le_card hsub

theorem power_sample (ζ : ℝ) (hζ : 0 < ζ) (hζ₁ : ζ < 1/4) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ},
      N ≤ Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₂ → 4*d₁+3*d₂ ≤ 1 →
      ∃ X ⊆ C.graph.edgeFinset,
        (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ 2*C.order^(1-ζ)) ∧
        ∀ u v, C.graph.Adj u v → C.order^(1-2*ζ)/4 ≤
          ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card := by
  have htail := eventually_polynomial_exp_rpow_lt (a := 1-4*ζ) (c := 1/2048) (ε := 1)
    (by linarith) (by norm_num) (by norm_num) 2 4
  have htail' := htail.natCast_atTop
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp htail'
  refine ⟨max N₀ 1,?_⟩
  intro V _ C d₁ d₂ hN hd h₂ hreg
  have hn : (1 : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_right N₀ 1).trans hN
  have hn₀ : 0 < C.order := by linarith
  let p := C.order^(-ζ)
  let θ := p^2/16
  have hp : 0 < p := Real.rpow_pos_of_pos hn₀ _
  have hp₁ : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθp : θ ≤ p := by
    dsimp [θ]
    nlinarith [mul_le_mul_of_nonneg_left hp₁ hp.le]
  have hprod : p*C.order = C.order^(1-ζ) := by
    rw [show 1-ζ = -ζ+1 by ring,Real.rpow_add hn₀,Real.rpow_one]
  have hprodK (k : ℕ) : p^k*C.order = C.order^((-ζ)*(k : ℝ)+1) := calc
    _ = C.order^((-ζ)*(k : ℝ))*C.order := by
      dsimp [p]
      rw [Real.rpow_mul hn₀.le,Real.rpow_natCast]
    _ = C.order^((-ζ)*(k : ℝ))*C.order^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_add hn₀ _ _).symm
  have hprod₂ : p^2*C.order = C.order^(1-2*ζ) := by
    rw [hprodK]
    congr 1
    norm_num; ring
  have hpow : θ^2*C.order/8 = (1/2048)*C.order^(1-4*ζ) := calc
    _ = (1/2048)*(p^4*C.order) := by dsimp [θ]; ring
    _ = _ := by
      rw [hprodK]
      congr 1
      norm_num; ring
  have hbudget : 2*(C.order+C.order^2)*Real.exp (-(θ^2*C.order/8)) < 1 := by
    rw [hpow]
    have hb : 4*C.order^2*Real.exp (-((1/2048)*C.order^(1-4*ζ))) < 1 :=
      hN₀ _ ((le_max_left _ _).trans hN)
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans_lt hb
    nlinarith [mul_le_mul_of_nonneg_left hn hn₀.le]
  obtain ⟨X,hX,hDeg,hCand⟩ := select_mixed_sample C hd h₂ hreg ⊥ 0 (by simp) p θ hp.le hp₁ hθ (hθp.trans hp₁) hbudget
  refine ⟨X,hX.trans sdiff_subset,?_,?_⟩
  · intro v
    calc
      _ ≤ (p+θ)*C.order := hDeg v
      _ ≤ (p+p)*C.order := mul_le_mul_of_nonneg_right (add_le_add_right hθp _) hn₀.le
      _ = _ := by rw [← hprod]; ring
  · intro u v huv
    have hy := hCand u v huv
    rw [← hprod₂]
    dsimp [θ] at hy
    norm_num at hy
    linarith only [hy,show 0 ≤ p^2*C.order by positivity]


/-- Ordinary triangle divisibility. No lattice membership is assumed. -/
def Div3 {V : Type} (L : Finset (Sym2 V)) : Prop :=
  3 ∣ L.card ∧ ∀ v, 2 ∣ (L.filter (fun e => v ∈ e)).card

lemma div_empty {V : Type} : Div3 (∅ : Finset (Sym2 V)) := by simp [Div3]

lemma div_remove {V : Type} [Fintype V] (C : Complex V)
    {E F : Finset (Sym2 V)} {P : Finset (Finset V)} (h : Div3 E)
    (hP : IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) F P)
    (hF : F ⊆ E) : Div3 (E \ F) := by
  obtain ⟨h₀,h₁⟩ := compatible_residual_divisible C F (isPhysical_of_isDecomposition hP)
  refine ⟨?_,fun v => ?_⟩
  · rw [card_sdiff_of_subset hF]
    exact Nat.dvd_sub h.1 h₀
  · have hf : (E \ F).filter (fun e => v ∈ e) =
        E.filter (fun e => v ∈ e) \ F.filter (fun e => v ∈ e) := by
      ext e
      simp only [mem_filter,Finset.mem_sdiff]
      tauto
    rw [hf,card_sdiff_of_subset (filter_subset_filter _ hF)]
    exact Nat.dvd_sub (h.2 v) (h₁ v)


theorem divisible_leftover {V : Type} [Fintype V] (C : Complex V) (X A Y : Finset (Sym2 V))
    (hX : X ⊆ edges (TypedEncoding.host C)) (hA : A ⊆ edges (TypedEncoding.host C)) (hXA : Disjoint X A) (hYX : Y ⊆ X)
    (hfull : Div3 (edges (TypedEncoding.host C))) {used basal : Finset (Finset V)}
    (hused : IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) ((edges (TypedEncoding.host C) \ (X ∪ A)) ∪ Y) used)
    (hbasal : IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) A basal) :
    Div3 (X \ Y) := by
  let B := (edges (TypedEncoding.host C) \ (X ∪ A)) ∪ Y
  have hB : B ⊆ edges (TypedEncoding.host C) := union_subset sdiff_subset (hYX.trans hX)
  have hBA : Disjoint B A := disjoint_union_left.mpr
    ⟨sdiff_disjoint.mono_right subset_union_right,hXA.mono_left hYX⟩
  have hrem : edges (TypedEncoding.host C) \ (B ∪ A) = X \ Y := by
    ext e
    simp only [B,Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨he,hn⟩
      have hna : e ∉ A := fun ha => hn (Or.inr ha)
      have hny : e ∉ Y := fun hy => hn (Or.inl (Or.inr hy))
      have hx : e ∈ X := by
        by_contra hx
        exact hn (Or.inl (Or.inl ⟨he,fun h => h.elim hx hna⟩))
      exact ⟨hx,hny⟩
    · rintro ⟨hx,hny⟩
      exact ⟨hX hx,fun h => h.elim (fun hz => hz.elim (fun hk => hk.2 (Or.inl hx)) hny)
        (Finset.disjoint_left.mp hXA hx)⟩
  rw [← hrem]
  exact div_remove C hfull (hused.union hbasal hBA) (union_subset hB hA)

theorem complete_divisible_prefix {V : Type} [Fintype V] [Nonempty V] (C : Complex V)
    (X A L : Finset (Sym2 V)) (pre : Finset (Finset V)) (D K : ℕ)
    (hX : X ⊆ edges (TypedEncoding.host C)) (hA : A ⊆ edges (TypedEncoding.host C)) (hXA : Disjoint X A)
    (hfull : Div3 (edges (TypedEncoding.host C)))
    (hK : 0 < K) (hKD : 32*D ≤ K) (hdeg : ∀ a : V, (L.filter (fun f => a ∈ f)).card ≤ D)
    (hcand : ∀ u v, C.graph.Adj u v → K ≤ ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card)
    (habsorb : ∀ R ⊆ X, Div3 R →
      ∃ tail, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) tail) :
    let E := edges (TypedEncoding.host C)
    let F := E \ (X ∪ A)
    L ⊆ F →
    IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (F \ L) pre →
    ∃ all, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) E all ∧
      (all.image triEdges).filter (· ⊆ F) = pre.image triEdges := by
  intro E F hLF hpre
  have hXF : Disjoint X F := sdiff_disjoint.symm.mono_left subset_union_left
  have hAF : Disjoint A F := sdiff_disjoint.symm.mono_left subset_union_right
  have hlabel (e : Sym2 V) : ∃ u v : V, s(u,v) = e := by
    induction e using Sym2.ind with
    | _ u v => exact ⟨u,v,rfl⟩
  choose u v huv using hlabel
  have hadj (e : Sym2 V) (he : e ∈ L) : C.graph.Adj (u e) (v e) := by
    have he' : e ∈ E := (mem_sdiff.mp (hLF he)).1
    rw [← huv e] at he'
    exact (mem_filter.mp he').2
  let candidate (e : Sym2 V) := (C.link (u e) (v e)).filter (fun z => reserveSides (u e) (v e) z ⊆ X)
  have hc (e : Sym2 V) (he : e ∈ L) : K ≤ (candidate e).card := hcand _ _ (hadj e he)
  have hs (e : Sym2 V) (_ : e ∈ L) (z : V) (hz : z ∈ candidate e) :
      z ≠ u e ∧ z ≠ v e ∧ reserveSides (u e) (v e) z ⊆ X ∧
        IsAllowed (TypedEncoding.host C) (TypedEncoding.types C) ({u e,v e,z} : Finset V) := by
    obtain ⟨hz,hXz⟩ := mem_filter.mp hz
    have hf := C.mem_link.mp hz
    have hn := C.tri_ne hf
    exact ⟨hn.2.1.symm,hn.2.2.symm,hXz,(TypedEncoding.isAllowed_iff C _).mpr hf⟩
  obtain ⟨basal,hbasal⟩ := habsorb ∅ (empty_subset _) (div_empty)
  rw [union_empty] at hbasal
  have habsorb' (Y : Finset (Sym2 V)) (hYX : Y ⊆ X) (U : Finset (Finset V))
      (hU : IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (F ∪ Y) U) :
      ∃ tail, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ (X \ Y)) tail :=
    habsorb (X \ Y) sdiff_subset
      (divisible_leftover C X A Y hX hA hXA hYX hfull hU hbasal)
  obtain ⟨all,hAll,hRead⟩ := complete_prefix_with_reserve (TypedEncoding.host C) (TypedEncoding.types C)
    F X A L pre hLF hXF hAF hXA.symm hpre u v (fun e _ => huv e) (fun e he => (hadj e he).ne)
    candidate D K hK hKD hdeg hc hs habsorb'
  have hUnion : F ∪ X ∪ A = E := by
    rw [union_assoc,sdiff_union_of_subset (union_subset hX hA)]
  exact ⟨all,hUnion ▸ hAll,hRead⟩

theorem complete_divisible_greedy {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} [Nonempty V] (C J : Complex V)
    (X A : Finset (Sym2 V)) (hfaces : J.faces ⊆ C.faces)
    (hJ : J.graph.edgeFinset = edges (TypedEncoding.host C) \ (X ∪ A))
    (hX : X ⊆ edges (TypedEncoding.host C)) (hA : A ⊆ edges (TypedEncoding.host C)) (hXA : Disjoint X A)
    (hfull : Div3 (edges (TypedEncoding.host C)))
    (D K : ℕ) (hK : 0 < K) (hKD : 32*D ≤ K)
    (hcand : ∀ u v, C.graph.Adj u v → K ≤ ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card)
    (habsorb : ∀ R ⊆ X, Div3 R →
      ∃ tail, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) tail)
    (w : Finset (Sym2 V) → ℝ) (γ : ℝ) (k : ℕ → ℝ)
    (ω : Fin n → (Finset (Finset (Sym2 V)) × Bool) → Option (Finset (Sym2 V)))
    (t : ℕ) (ht : t ≤ n) :
    let E := J.graph.edgeFinset
    let H := J.faces.image triEdges
    let Y := frozenGreedyRun E H w γ k t ω
    Y.running = true →
    (∀ v : V, resourceCount (physicalVertexStar v) Y ≤ (D : ℝ)) →
    ∃ all, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)) all ∧
      (all.image triEdges).filter (· ⊆ E) = frozenGreedyPrefix E H w γ k ω t := by
  intro E H Y hrun hDeg
  have hFree : Y.free ⊆ E := frozenGreedyRun_free_subset E H w γ k ω t
  have hPhysicalDeg (v : V) : ((Y.free).filter (fun e => v ∈ e)).card ≤ D := by
    have heq : (Y.free).filter (fun e => v ∈ e) = Y.free ∩ physicalVertexStar v := by
      ext e
      simp only [mem_filter,mem_inter,mem_physicalVertexStar]
    rw [heq]
    have h := hDeg v
    change ((Y.free ∩ physicalVertexStar v).card : ℝ) ≤ D at h
    exact_mod_cast h
  obtain ⟨pre,hPre,hPack⟩ := physical_prefix_of_running_greedy C J hfaces w γ k ω t ht hrun
  have hF : E = edges (TypedEncoding.host C) \ (X ∪ A) := hJ
  change IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (E \ Y.free) pre at hPack
  have hDec : (‹DecidableEq V›) = (fun a b : V => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hFc := hF
  rw [hDec] at hFc hPack hPhysicalDeg hcand habsorb
  rw [hFc] at hFree hPack
  obtain ⟨all,hAll,hRead⟩ := complete_divisible_prefix C X A Y.free pre D K hX hA hXA hfull
    hK hKD hPhysicalDeg hcand habsorb hFree hPack
  rw [← hFc,← hDec] at hRead
  exact ⟨all,hAll,hRead.trans hPre⟩

theorem divisible_design_log_lower {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {n t m : ℕ} (C J : Complex V)
    (X A : Finset (Sym2 V)) (hfaces : J.faces ⊆ C.faces)
    (hJ : J.graph.edgeFinset = edges (TypedEncoding.host C) \ (X ∪ A))
    (hX : X ⊆ edges (TypedEncoding.host C)) (hA : A ⊆ edges (TypedEncoding.host C)) (hXA : Disjoint X A)
    (hfull : Div3 (edges (TypedEncoding.host C)))
    (D K : ℕ) (hK : 0 < K) (hKD : 32*D ≤ K)
    (hcand : ∀ u v, C.graph.Adj u v → K ≤ ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card)
    (habsorb : ∀ R ⊆ X, Div3 R →
      ∃ tail, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) tail)
    (x : Face J → ℝ) (q : UnorderedEdge J → ℝ)
    {B γ : ℝ} (hN : 0 < J.order) (hγ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hx : ∀ u, 0 < x u) (hxLoad : ∀ e, ∑ u, unorderedMatrix J e u*x u = 1)
    (hg : ∀ u, Real.log (J.order*x u) = ∑ e, unorderedMatrix J e u*q e) (hB : ∀ e, |q e| ≤ B)
    (w : Finset (Sym2 V) → ℝ) (hw : ∀ T, 0 ≤ w T) (hwx : ∀ u : Face J, w (triEdges u.val) = x u)
    (ht : t ≤ n) (hm : t ≤ m) (hmpos : 0 < m) (hbm : (m : ℝ) ≤ (J.graph.edgeFinset.card : ℝ)/3)
    (hbm' : (J.graph.edgeFinset.card : ℝ)/3 ≤ (m : ℝ)+1) :
    let E := J.graph.edgeFinset
    let H := J.faces.image triEdges
    let b := (E.card : ℝ)/3
    let k := relativeScale b
    let Y := frozenGreedyRun (n := n) E H w γ k
    let p := decisionTableLaw (fun _ : Fin n => frozenGreedyKernel w)
    let good := fun ω => (Y t ω).running = true ∧
      (∀ i < t, ∀ e ∈ (Y i ω).free, |(Y i ω).relative e| ≤ γ) ∧
      ∀ v : V, resourceCount (physicalVertexStar v) (Y t ω) ≤ (D : ℝ)
    (1/2 : ℝ) ≤ pProb p good →
    let err := (t : ℝ)*(γ/(1-γ))+5*t/((m : ℝ)+1-t)+((E.card-3*t : ℕ) : ℝ)*B
    (exactDesigns C).Nonempty ∧
    (∑ u, Real.negMulLog (x u))-2*b -
      ((b-t)*Real.log J.order+((m-t : ℕ) : ℝ)*Real.log m+err+Real.log 2) ≤
      Real.log (exactDesigns C).card := by
  intro E H b k Y p good hp err
  let images := (exactDesigns C).image (fun P => P.image triEdges)
  have hComplete (ω) (hω : good ω) :
      ∃ P ∈ images, P.filter (· ⊆ E) = frozenGreedyPrefix E H w γ k ω t := by
    obtain ⟨all,hAll,hRead⟩ := complete_divisible_greedy C J X A hfaces hJ hX hA hXA hfull
      D K hK hKD hcand habsorb w γ k ω t ht hω.1 hω.2.2
    refine ⟨all.image triEdges,mem_image_of_mem _ ?_,hRead⟩
    exact mem_filter.mpr ⟨mem_univ _,hAll⟩
  have hex : ∃ ω, good ω := by
    by_contra hn
    have hnone : ∀ ω, ¬ good ω := not_exists.mp hn
    have hz : pProb p good = 0 := by simp [pProb,pE,hnone]
    linarith only [hp,hz]
  obtain ⟨ω,hω⟩ := hex
  obtain ⟨_,hmem,_⟩ := hComplete ω hω
  obtain ⟨F,hF,_⟩ := mem_image.mp hmem
  refine ⟨⟨F,hF⟩,?_⟩
  have hLower := gibbs_completion_log_lower J x q hN hγ hγ₁ hx hxLoad hg hB w hw hwx
    ht hm hmpos hbm hbm' images good (fun ω hω => hω.1)
    (fun ω hω i e he => hω.2.1 i i.isLt e he) hComplete hp
  change _ ≤ Real.log images.card at hLower
  rwa [exactDesigns_card_edge_images C] at hLower

theorem divisible_power_lower {a ζ β χ δ c₀ W B : ℝ}
    (hζ : 0 < ζ) (hζa : 2*ζ < a)
    (hβ : 0 < β) (hχ : a < χ) (hδ : 0 < δ)
    (hχ₁ : χ < 1/2-(5+δ)*a-β) (hc₀ : 0 < c₀) (hW : 0 ≤ W) (hB : 0 ≤ B) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (C J : Complex V),
      N ≤ Fintype.card V → let n := J.order
      let b := (J.graph.edgeFinset.card : ℝ)/3
      c₀*n^2 ≤ b → b ≤ n^2 →
      ∀ (X A : Finset (Sym2 V)),
        J.faces ⊆ C.faces → J.graph.edgeFinset = edges (TypedEncoding.host C) \ (X ∪ A) →
        X ⊆ edges (TypedEncoding.host C) → A ⊆ edges (TypedEncoding.host C) → Disjoint X A →
        Div3 (edges (TypedEncoding.host C)) →
        (∀ u v, C.graph.Adj u v → n^(1-2*ζ)/4 ≤
          ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card) →
        (∀ R ⊆ X, Div3 R →
          ∃ tail, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) tail) →
        ∀ (x : Face J → ℝ) (q : UnorderedEdge J → ℝ),
          (∀ u, 0 < x u ∧ x u ≤ W/n) →
          (∀ e, ∑ u, unorderedMatrix J e u*x u = 1) →
          (∀ u, Real.log (n*x u) = ∑ e, unorderedMatrix J e u*q e) →
          (∀ e, |q e| ≤ B) →
          (exactDesigns C).Nonempty ∧
          (∑ u, Real.negMulLog (x u))-2*b-(7*Real.log n+7+6*B)*n^(2-a) ≤
            Real.log (exactDesigns C).card := by
  have ha : 0 < a := by linarith only [hζ,hζa]
  have ha₁ := (history_exponent_margins ha hβ hχ hδ hχ₁).1
  obtain ⟨N₁,hN₁⟩ := eventually_gibbs_good_histories ha hβ hχ hδ hχ₁ hc₀ hW
  obtain ⟨N₂,hN₂⟩ := eventually_power_cover_budget hζ hζa (by linarith) (show 0 ≤ (8 : ℝ) by norm_num)
  have hp := (tendsto_rpow_atTop (show 0 < 2-a by linarith)).eventually_ge_atTop (1/c₀)
  have hg' := (tendsto_rpow_neg_atTop (ha.trans hχ)).eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp (hp.and hg').natCast_atTop
  refine ⟨max (max N₁ N₂) (max N₃ 2),?_⟩
  intro V _ _ C J hn n b hb₀ hb₁ X A hfaces hJ hX hA hXA hfull hcand habsorb x q hx hload hg hq
  have hn₁ : N₁ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn₃ : N₃ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnOrder : 2 ≤ n := by
    unfold n Complex.order
    exact_mod_cast (le_max_right N₃ 2).trans ((le_max_right _ _).trans hn)
  have hnPos : 0 < n := by linarith
  let t := ⌊b*(1-n^(-a))⌋₊
  let m := ⌊b⌋₊
  let D := ⌈8*n^(1-a)⌉₊
  let K := ⌊n^(1-2*ζ)/4⌋₊
  let γ := n^(-χ)
  have hmass : 1 ≤ b*n^(-a) := by
    have h := (div_le_iff₀ hc₀).mp (hN₃ _ hn₃).1
    have heq : c₀*n^(2-a) = (c₀*n^2)*n^(-a) := by
      rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add hnPos]
      rfl
    rw [mul_comm] at h
    change 1 ≤ c₀*n^(2-a) at h
    rw [heq] at h
    exact h.trans (mul_le_mul_of_nonneg_right hb₀ (Real.rpow_nonneg hnPos.le _))
  have hb : 0 < b := (mul_pos hc₀ (by positivity : 0 < n^2)).trans_le hb₀
  obtain ⟨ht,_,hrem,hrem',_,_⟩ := power_counting_horizon (by linarith : 1 ≤ n) hb ha hmass
  obtain ⟨hK,hKD⟩ := hN₂ (Fintype.card V) hn₂
  let w : Finset (Sym2 V) → ℝ := fun T =>
    if h : ∃ u : Face J, triEdges u.val = T then x (Classical.choose h) else 0
  have hw (T : Finset (Sym2 V)) : 0 ≤ w T := by
    dsimp only [w]
    split
    · exact (hx _).1.le
    · exact le_rfl
  have hwx (u : Face J) : w (triEdges u.val) = x u := by
    have h : ∃ v : Face J, triEdges v.val = triEdges u.val := ⟨u,rfl⟩
    dsimp only [w]
    rw [dite_eq_left h]
    congr 1
    apply Subtype.ext
    have hv := Classical.choose_spec h
    ext v
    rw [mem_of_mem_triEdges_card (J.face_valid _ (Classical.choose h).property).card_eq,
      mem_of_mem_triEdges_card (J.face_valid _ u.property).card_eq,hv]
  have hwB (T : Finset (Sym2 V)) (hT : T ∈ J.faces.image triEdges) : w T ≤ W/n := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    exact (le_of_eq (hwx ⟨U,hU⟩)).trans (hx ⟨U,hU⟩).2
  obtain ⟨_,hm,hγ₀,hγ₁,hGood⟩ := hN₁ J hn₁ hb₀ hb₁ x w hload hw hwB hwx
  have hbm : (m : ℝ) ≤ b := Nat.floor_le hb.le
  have hbm' : b ≤ (m : ℝ)+1 := (Nat.lt_floor_add_one _).le
  obtain ⟨hex,hlower⟩ := divisible_design_log_lower (n := t) C J X A hfaces hJ hX hA hXA hfull
    D K hK hKD (fun u v huv => by simpa only [Nat.floor_natCast] using Nat.floor_mono (hcand u v huv)) habsorb
    x q hnPos hγ₀ hγ₁ (fun u => (hx u).1) hload hg hq w hw hwx le_rfl ht hm hbm hbm' hGood
  have hleft : 3*t ≤ J.graph.edgeFinset.card := by
    have h : (t : ℝ) ≤ b := (by exact_mod_cast ht : (t : ℝ) ≤ m).trans hbm
    have hc : (3 : ℝ)*t ≤ J.graph.edgeFinset.card := by dsimp [b] at h; linarith
    exact_mod_cast hc
  have hcast : ((J.graph.edgeFinset.card-3*t : ℕ) : ℝ) = 3*(b-t) := by
    rw [Nat.cast_sub hleft,Nat.cast_mul]
    dsimp [b]
    ring
  rw [hcast] at hlower
  have hErr := completion_error_at_power_horizon hnOrder ha (by linarith) hb hb₁ hm ht hbm hbm'
    hrem hrem' hγ₀ (hN₃ _ hn₃).2.le
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ n) (by linarith : -χ ≤ -a)) hB
  let err := (b-t)*Real.log n+((m-t : ℕ) : ℝ)*Real.log m+
    ((t : ℝ)*(γ/(1-γ))+5*t/((m : ℝ)+1-t)+3*(b-t)*B)+Real.log 2
  change (∑ u, Real.negMulLog (x u))-2*b-err ≤ Real.log (exactDesigns C).card at hlower
  refine ⟨hex,?_⟩
  change err ≤ (7*Real.log n+7+6*B)*n^(2-a) at hErr
  linarith only [hlower,hErr]


/-- The only installation statement needed by the count. It refers to
a given sparse X and every ordinarily divisible subset of X. -/
def Install (σ : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1/4 →
    ∃ U : ℝ, 0 < U ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁+d₂ ≤ 1/4-σ →
      ∀ X ⊆ C.graph.edgeFinset,
        (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ 2*C.order^(1-ζ)) →
        ∃ A : Finset (Sym2 (Fin n)),
          A ⊆ edges (TypedEncoding.host C) ∧ Disjoint X A ∧
          (∀ v, (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ U*C.order^(1-ζ)) ∧
          ∀ R ⊆ X, Div3 R →
            ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F

theorem sampled_installation {σ : ℝ} (hσ : 0 < σ) (hi : Install σ)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ₁ : ζ < 1/4) :
    ∃ U : ℝ, 0 < U ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n))
      {d₁ d₂ : ℝ}, N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁+d₂ ≤ 1/4-σ →
      ∃ X A : Finset (Sym2 (Fin n)),
        X ⊆ edges (TypedEncoding.host C) ∧ A ⊆ edges (TypedEncoding.host C) ∧ Disjoint X A ∧
        (∀ v, (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ U*C.order^(1-ζ)) ∧
        (∀ u v, C.graph.Adj u v → C.order^(1-2*ζ)/4 ≤
          ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card) ∧
        ∀ R ⊆ X, Div3 R →
          ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F := by
  obtain ⟨U,hU,N,hI⟩ := hi ζ hζ hζ₁
  obtain ⟨N',hh⟩ := power_sample ζ hζ hζ₁
  refine ⟨U,hU,max N N',?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ hreg
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hinst ▸ hd
  have hn' : N' ≤ Fintype.card (Fin n) := by simpa using (le_max_right _ _).trans hn
  obtain ⟨X,hX,hDX,hc⟩ := hh C hn' hd' h₂ (by linarith)
  rw [← hinst] at hDX hc
  obtain ⟨A,hA,hdis,hdeg,hcover⟩ := hI n C ((le_max_left _ _).trans hn) hd h₁ h₂ hreg X hX hDX
  refine ⟨X,A,?_,hA,hdis,hdeg,hc,hcover⟩
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,mem_edgeFinset.mp (hX he)⟩


theorem lower_of_install (σ s : ℝ) (hi : Install σ) (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (hs : 0 < s) (hs₁ : s < 1/24) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁+d₂ ≤ 1/4-σ →
      Div3 (edges (TypedEncoding.host C)) →
      (exactDesigns C).Nonempty ∧
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        (∑ T, Real.negMulLog (x T))-(2/3:ℝ)*C.graph.edgeFinset.card-
          K*C.order^(2-s) ≤ Real.log (exactDesigns C).card := by
  obtain ⟨a,ζ,δ,β,χ,hsζ,hζa,_,hδ,hβ,_,_,hχ,hχ₁⟩ := counting_exponent_window hs hs₁
  have hζ : 0 < ζ := hs.trans hsζ
  obtain ⟨U,hU,N₁,hReserve⟩ := sampled_installation hσ hi ζ hζ (by linarith)
  let p := mixed_uniformPotentialBound (9/σ) (globalPotentialFactor σ)
  let p' := mixed_uniformPotentialBound (9/(σ/2)) (globalPotentialFactor (σ/2))
  let K := max (Real.exp (6*p)) (max 1 (Real.exp (3*p)))
  let P := 2*|p|
  let B := 2*|p'|
  let W := Real.exp (3*p')
  let L := (P+2/3)/2+K/3+480*K/σ^2
  let M := max (7+6*B+2*U*L) (7+U/6)
  have hK : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hW : 0 < W := Real.exp_pos _
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hM : 0 < M :=
    (show 0 < 7+6*B+2*U*L by positivity).trans_le (le_max_left _ _)
  obtain ⟨N₂,hLower⟩ := divisible_power_lower hζ hζa hβ hχ hδ hχ₁
    (show (0 : ℝ) < 1/12 by norm_num) hW.le hB
  let ρ := min (σ/(2*U)) (σ^2/(1920*K^2*U))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  obtain ⟨N₃,hSmall⟩ := eventually_atTop.mp
    (RefinedAbsorption.eventually_rpow_le_mul_rpow (show 1-ζ < 1 by linarith) hρ).natCast_atTop
  obtain ⟨N₄,hErr⟩ := eventually_power_log_error hsζ (show 0 ≤ (1 : ℝ) by norm_num)
  refine ⟨2*M,by positivity,max (max N₁ N₂) (max (max N₃ N₄) 1),?_⟩
  intro n C d₁ d₂ hn hC h₁ h₂ hReg hDiv
  have hN₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hN₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hN₃ : N₃ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hN₄ : N₄ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hN : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hOrd : C.order = (n : ℝ) := by simp [Complex.order]
  have hn₁ : 1 ≤ C.order := by rw [hOrd]; exact_mod_cast hN
  have hn₀ : 0 < C.order := zero_lt_one.trans_le hn₁
  have hFin : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hFin
  let : Nonempty (Fin n) := ⟨u⟩
  have hReg' : 4*d₁+3*d₂ ≤ 1-4*σ := by linarith
  obtain ⟨X,A,hX,hA,hXA,hDeg,hCandidates,hAbsorb⟩ := hReserve n C hN₁ hC h₁ h₂ hReg
  have hInst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  rw [hInst] at hDeg hCandidates hAbsorb
  let : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  have hCclassical : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ := hInst ▸ hC
  let dG := U*C.order^(1-ζ)
  let J := restrictGraph C (C.graph.deleteEdges ((X ∪ A : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))))
  obtain ⟨hG,hF,hJE,hNLoss,hFLoss⟩ := reserve_deletion_geometry C (X ∪ A) (dG := dG) (by
    intro v
    convert hDeg v using 3)
  have hD : 0 ≤ dG := by dsimp only [dG]; positivity
  have hSmall' : dG ≤ U*ρ*C.order := by
    have hb := hSmall n hN₃
    rw [Real.rpow_one,← hOrd] at hb
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb hU.le
  have hσloss : dG ≤ (σ/2)*C.order := by
    have hρ' : ρ ≤ (σ/2)/U := by
      simpa only [div_div] using (min_le_left (σ/(2*U)) (σ^2/(1920*K^2*U)))
    apply hSmall'.trans
    apply mul_le_mul_of_nonneg_right _ hn₀.le
    rw [mul_comm U]
    exact (le_div_iff₀ hU).mp hρ'
  have hδ' : dG/C.order ≤ σ/2 := by
    apply (div_le_iff₀ hn₀).mpr
    exact hσloss
  have hRepair : 480*K*(2*dG+0)/(σ^2*C.order^2) < 1/(K*C.order) := by
    have hρ' : ρ ≤ (σ^2/(1920*K^2))/U := by
      simpa only [div_div] using (min_le_right (σ/(2*U)) (σ^2/(1920*K^2*U)))
    have hh := hSmall'.trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hU).mp hρ' |> fun h => by simpa only [mul_comm ρ U] using h) hn₀.le)
    have heq : 480*K*(2*((σ^2/(1920*K^2))*C.order)+0)/(σ^2*C.order^2) =
        1/(2*(K*C.order)) := by field_simp [hσ.ne',hK₀.ne',hn₀.ne']; ring
    have hh' : 480*K*(2*dG+0)/(σ^2*C.order^2) ≤ 1/(2*(K*C.order)) := by
      rw [← heq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hh]) (by positivity)) (by positivity)
    apply hh'.trans_lt
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith only [mul_pos hK₀ hn₀]
  have hJD : J.Dense (d₁+dG/C.order) d₂ := by
    simpa only [zero_div,add_zero] using (sparse_deletion_geometry C J u hCclassical hG hNLoss hFLoss).1
  have hJReg : 4*(d₁+dG/C.order)+3*d₂ ≤ 1-4*(σ/2) := by
    linarith only [hReg',hδ']
  have hJ₁ : 0 ≤ d₁+dG/C.order := add_nonneg h₁ (div_nonneg hD hn₀.le)
  have hJHalf : d₁+dG/C.order ≤ 1/2 := by linarith only [hJReg,hσ,h₂]
  obtain ⟨hMass₀,hMass₁⟩ := dense_host_quadratic_mass J hJD hJHalf
  obtain ⟨w,q,hwLoad,hwOpt,hwG,hwCap,hq⟩ := mixed_optimum
    C hCclassical h₁ h₂ hσ hσ₁ hFin hReg'
  obtain ⟨y,r,hyLoad,hyOpt,hyG,hyCap,hr⟩ := mixed_optimum
    J hJD hJ₁ h₂ (by positivity : 0 < σ/2) (by linarith : σ/2 ≤ 1) hFin hJReg
  have hy (T : Face J) : 0 < y T ∧ y T ≤ W/J.order :=
    ⟨(div_pos (Real.exp_pos _) hn₀).trans_le (hyCap T).1,(hyCap T).2⟩
  have hw (T : Face C) : 1/(K*C.order) ≤ w T ∧ w T ≤ K/C.order := by
    have hK₁ : Real.exp (6*p) ≤ K := le_max_left _ _
    have hK₂ : Real.exp (3*p) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨?_,(hwCap T).2.trans (div_le_div_of_nonneg_right hK₂ hn₀.le)⟩
    calc
      _ = (1/K)/C.order := by ring
      _ ≤ Real.exp (-(6*p))/C.order := div_le_div_of_nonneg_right
        (by rw [Real.exp_neg,← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hK₁) hn₀.le
      _ ≤ _ := by simpa only [p,neg_mul] using (hwCap T).1
  have hwPos (T : Face C) : 0 < w T := (div_pos zero_lt_one (mul_pos hK₀ hn₀)).trans_le (hw T).1
  have hp (e : UnorderedEdge C) : |q e| ≤ P :=
    (hq e).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hr' (e : UnorderedEdge J) : |r e| ≤ B :=
    (hr e).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hStable := pd_sparse_deletion_normalized_entropy_stability C J hCclassical h₁ h₂ hσ hσ₁ hFin
    hK hP hReg' hG hF hD (le_refl 0) hNLoss hFLoss
    (by simpa only [zero_div,add_zero] using hδ') hRepair w q hw hp hwLoad hwG
    y (fun T => (hy T).1) hyLoad hyOpt
  obtain ⟨heLoss₀,heLoss₁⟩ := skeleton_edge_loss C J hG hNLoss
  have hTransfer := transfer_counting_entropy C J w y hwLoad hyLoad hn₁ heLoss₀ heLoss₁ hStable
  have hHostE : edges (TypedEncoding.host C) = C.graph.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [TypedTriangle.edges,mem_filter,mem_univ,true_and,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      rfl
  obtain ⟨hExists,hCount⟩ := hLower C J (by simpa using hN₂) hMass₀ hMass₁ X A hF (by rwa [hHostE])
    hX hA hXA hDiv (by
      simpa only [show J.order = C.order from rfl] using hCandidates) hAbsorb y r hy hyLoad hyG hr'
  have hLog : 0 ≤ Real.log C.order := Real.log_nonneg hn₁
  have hPow : C.order^(2-a) ≤ C.order^(2-ζ) :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hScale : C.order*C.order^(1-ζ) = C.order^(2-ζ) := by
    calc
      _ = C.order^(1 : ℝ)*C.order^(1-ζ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn₀]; congr 1; ring
  have hErrC : (Real.log C.order+1)*C.order^(2-ζ) ≤ 2*C.order^(2-s) := by
    simpa only [hOrd,show (1 : ℝ)+1=2 by norm_num] using hErr n hN₄
  have hBudget : L*C.order*(2*dG+0)+(C.order*dG/2)*Real.log C.order/3+
      (7*Real.log C.order+7+6*B)*C.order^(2-a) ≤ (2*M)*C.order^(2-s) := by
    have hb := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 7*Real.log C.order+7+6*B by positivity)
    have he := mul_le_mul_of_nonneg_left hErrC hM.le
    have hcoeff : 2*U*L + U*Real.log C.order/6 + (7*Real.log C.order+7+6*B) ≤
        M*(Real.log C.order+1) := by
      have hconstant : 7+6*B+2*U*L ≤ M := le_max_left _ _
      have hlogCoeff : 7+U/6 ≤ M := le_max_right _ _
      have hlogTerm := mul_le_mul_of_nonneg_right hlogCoeff hLog
      nlinarith only [hconstant,hlogTerm]
    have hc := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hn₀.le (2-ζ))
    dsimp only [dG]
    have hR (a b : ℝ) : a * (C.order * (U*C.order^(1-ζ))) * b =
        a*U*C.order^(2-ζ)*b := by rw [← hScale]; ring
    have hs₁' := hR (2*L) 1
    have hs₂' := hR (1/6) (Real.log C.order)
    nlinarith only [hb,he,hc,hs₁',hs₂']
  rw [hInst]
  refine ⟨hExists,w,hwPos,hwLoad,hwOpt,?_⟩
  rw [show J.order = C.order from rfl] at hCount
  dsimp only [L] at hBudget
  linarith only [hTransfer,hCount,hBudget]

theorem uniform_upper (σ : ℝ) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ},
        0 < Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ →
        4*d₁+3*d₂ ≤ 1-4*σ →
        ∃ x : Face C → ℝ,
          (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
          (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
            (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
            (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
          ((exactDesigns C).card : ℝ) ≤ Real.exp
            ((∑ T, Real.negMulLog (x T))-(2/3:ℝ)*C.graph.edgeFinset.card+
              K*C.order^(3/2 : ℝ)) := by
  let U := mixed_uniformPotentialBound (9/σ) (globalPotentialFactor σ)
  let W := Real.exp (3*U)
  let K := Real.pi*Real.sqrt W/6
  have hW : 0 < W := Real.exp_pos _
  refine ⟨K,by dsimp only [K]; positivity,?_⟩
  intro V _ C d₁ d₂ hV hC h₁ h₂ hReg
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hV
  have hn := C.order_pos u
  obtain ⟨x,q,hload,hmax,hG,hCap,_⟩ :=
    mixed_optimum C hC h₁ h₂ hσ hσ₁ hV hReg
  have hx (T : Face C) : 0 < x T := (div_pos (Real.exp_pos _) hn).trans_le (hCap T).1
  refine ⟨x,hx,hload,hmax,(physical_gibbs_count_upper C x q hn (fun T => ⟨hx T,(hCap T).2⟩)
    hload hG).trans (Real.exp_le_exp.mpr ?_)⟩
  have hE : 2*(C.graph.edgeFinset.card : ℝ) ≤ C.order^2 := by
    have h := C.graph.two_mul_card_edgeFinset
    have hcard : 2*C.graph.edgeFinset.card ≤ (Fintype.card V)^2 := by
      rw [h]
      simpa only [card_univ,Fintype.card_prod,pow_two] using
        (Finset.card_filter_le (s := (univ : Finset (V × V))) (p := fun e => C.graph.Adj e.1 e.2))
    unfold Complex.order
    exact_mod_cast hcard
  have hcoef : Real.pi*Real.sqrt (W/C.order)/3 = 2*(K/(Real.sqrt C.order)) := by
    rw [Real.sqrt_div hW.le]
    unfold K
    ring
  have hp : C.order^2/(Real.sqrt C.order) = C.order^(3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_sub hn]
    congr 1
    norm_num
  have h := (mul_le_mul_of_nonneg_right hE
    (show 0 ≤ K/(Real.sqrt C.order) by dsimp only [K]; positivity))
  have heq : C.order^2*(K/(Real.sqrt C.order)) = K*C.order^(3/2 : ℝ) := by
    rw [← hp]
    ring
  rw [heq] at h
  have hh : (C.graph.edgeFinset.card : ℝ) * ((-2+Real.pi*Real.sqrt (W/C.order))/3) =
      -(2/3:ℝ)*C.graph.edgeFinset.card+
        (2*(C.graph.edgeFinset.card : ℝ))*(K/(Real.sqrt C.order)) := by
    rw [show Real.pi*Real.sqrt (W/C.order) = 3*(2*(K/Real.sqrt C.order)) by linarith only [hcoef]]
    ring
  rw [hh]
  linarith only [h]

theorem enumeration_of_install (σ s : ℝ) (hi : Install σ) (hσ : 0 < σ)
    (hσ₁ : σ ≤ 1) (hs : 0 < s) (hs₁ : s < 1/24) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁+d₂ ≤ 1/4-σ →
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        let S := ∑ T, Real.negMulLog (x T)
        let m := (C.graph.edgeFinset.card : ℝ)
        ((exactDesigns C).card : ℝ) ≤ Real.exp (S-(2/3:ℝ)*m+K*C.order^(3/2 : ℝ)) ∧
        (Div3 (edges (TypedEncoding.host C)) →
          (exactDesigns C).Nonempty ∧
          |Real.log (exactDesigns C).card-(S-(2/3:ℝ)*m)| ≤ K*C.order^(2-s)) := by
  obtain ⟨K₁,hK₁,hUpper⟩ := uniform_upper σ hσ hσ₁
  obtain ⟨K₂,_,N₂,hLower⟩ := lower_of_install σ s hi hσ hσ₁ hs hs₁
  let K := max K₁ K₂
  have hk₁ : K₁ ≤ K := le_max_left _ _
  have hk₂ : K₂ ≤ K := le_max_right _ _
  have hk : 0 < K := hK₁.trans_le hk₁
  refine ⟨K,hk,max N₂ 1,?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ hReg
  have hRegSlack : 4*d₁+3*d₂ ≤ 1-4*σ := by linarith
  have hN₂ : N₂ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : 1 ≤ n := (le_max_right _ _).trans hn
  have hOrd : 1 ≤ C.order := by
    unfold Complex.order
    simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hn₁)
  have hFin : 0 < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  have hInst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hInst ▸ hd
  obtain ⟨x,hx,hload,hOpt,hup⟩ := hUpper C hFin hd' h₁ h₂ hRegSlack
  rw [← hInst] at hload hOpt
  refine ⟨x,hx,hload,hOpt,?_,?_⟩
  · refine hup.trans (Real.exp_le_exp.mpr ?_)
    exact add_le_add_right (mul_le_mul_of_nonneg_right hk₁ (Real.rpow_nonneg (by linarith : 0 ≤ C.order) _)) _
  · intro hCompat
    obtain ⟨hDesign,y,hy,hyLoad,hyOpt,hlo⟩ := hLower n C hN₂ hd h₁ h₂ hReg hCompat
    have hEqual : (∑ T, Real.negMulLog (y T)) = ∑ T, Real.negMulLog (x T) :=
      le_antisymm (hOpt y (fun T => (hy T).le) hyLoad) (hyOpt x (fun T => (hx T).le) hload)
    rw [hEqual] at hlo
    have hlog := (Real.log_le_iff_le_exp (by exact_mod_cast hDesign.card_pos)).mpr hup
    have hp : C.order^(3/2 : ℝ) ≤ C.order^(2-s) :=
      Real.rpow_le_rpow_of_exponent_le hOrd (by linarith)
    have hEu := mul_le_mul_of_nonneg_left hp hK₁.le
    have hE1 := mul_le_mul_of_nonneg_right hk₁ (Real.rpow_nonneg (by linarith : 0 ≤ C.order) (2-s))
    have hE2 := mul_le_mul_of_nonneg_right hk₂ (Real.rpow_nonneg (by linarith : 0 ≤ C.order) (2-s))
    refine ⟨hDesign,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith only [hlo,hE2]
    · linarith only [hlog,hEu,hE1]

#print axioms DLP.PaperD.pd_sparse_deletion_normalized_entropy_stability
#print axioms DLP.PaperD.power_sample
#print axioms DLP.PaperD.div_remove
#print axioms DLP.PaperD.complete_divisible_prefix
#print axioms DLP.PaperD.divisible_power_lower
#print axioms DLP.PaperD.sampled_installation
#print axioms DLP.PaperD.lower_of_install
#print axioms DLP.PaperD.uniform_upper
#print axioms DLP.PaperD.enumeration_of_install

/-! Finite switch checks. Edges are canonically ordered pairs. Checking for repeated
edges in the expanded list rules out double covers. -/
namespace Models
abbrev E := ℕ × ℕ
abbrev T := ℕ × ℕ × ℕ

def key (a b : ℕ) : E := (min a b, max a b)
def boundary (ts : List T) : List E :=
  ts.flatMap fun (a,b,c) => [key a b,key a c,key b c]

def exactCover (ts : List T) (es : List E) : Prop :=
  (boundary ts).Nodup ∧ es.Nodup ∧ (boundary ts).length = es.length ∧
  (boundary ts).all (fun e => es.contains e) = true ∧
  (boundary ts).all (fun e => decide (e.1 < e.2)) = true

instance (ts : List T) (es : List E) : Decidable (exactCover ts es) := by
  unfold exactCover
  infer_instance

def octOff : List T := [(3,4,2),(3,1,5),(0,4,5)]
def octOn : List T := [(3,1,2),(0,4,2),(0,1,5),(3,4,5)]
def octPrivate : List E :=
  [(0,4),(0,5),(1,3),(1,5),(2,3),(2,4),(3,4),(3,5),(4,5)]

theorem octahedron :
    exactCover octOff octPrivate ∧
    exactCover octOn (octPrivate ++ [(0,1),(0,2),(1,2)]) ∧
    (octOff ++ octOn).all (fun (a,b,c) => decide (3 ≤ max a (max b c))) = true := by
  decide +kernel

def hingeCheck (p q : List T) (h : List E) : Prop :=
  exactCover p (h ++ [(0,2),(1,2)]) ∧ exactCover q (h ++ [(0,3),(1,3)]) ∧
  h.length = 13 ∧ h.all (fun e => decide (4 ≤ e.2)) = true ∧
  (p ++ q).all (fun (a,b,c) => decide (4 ≤ max a (max b c))) = true

instance (p q : List T) (h : List E) : Decidable (hingeCheck p q h) := by
  unfold hingeCheck
  infer_instance

theorem hinge_one :
    hingeCheck [(2,0,4),(3,4,5),(2,5,6),(3,6,7),(2,7,1)]
      [(3,0,4),(2,4,5),(3,5,6),(2,6,7),(3,7,1)]
      [(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),
       (0,4),(4,5),(5,6),(6,7),(1,7)] := by
  decide +kernel

theorem hinge_two :
    hingeCheck [(4,0,2),(1,2,5),(4,5,6),(1,6,7),(4,7,3)]
      [(4,2,5),(1,5,6),(4,6,7),(1,7,3),(4,3,0)]
      [(1,5),(1,6),(1,7),(0,4),(2,4),(4,5),(4,6),(4,7),
       (3,4),(2,5),(5,6),(6,7),(3,7)] := by
  decide +kernel

theorem local_slack {du dv f k n σ : ℝ} (hu : (3/4+σ)*n ≤ du)
    (hv : n-dv+f ≤ (1/4-σ)*n) (hk : du+dv-n-f ≤ k) :
    2*du+4*σ*n ≤ 3*k ∧ (1/2+2*σ)*n ≤ k := by
  constructor <;> linarith

theorem fourth_vertex {a b x y ab xb ay xy n σ : ℝ}
    (h₁ : a+ab ≤ (1/4-σ)*n) (h₂ : b+xb ≤ (1/4-σ)*n)
    (h₃ : y+ay ≤ (1/4-σ)*n) (h₄ : x+xy ≤ (1/4-σ)*n) :
    4*σ*n ≤ n-(a+b+x+y+ab+xb+ay+xy) := by linarith
end Models

#print axioms DLP.PaperD.Models.octahedron
#print axioms DLP.PaperD.Models.hinge_one
#print axioms DLP.PaperD.Models.hinge_two
#print axioms DLP.PaperD.Models.local_slack
#print axioms DLP.PaperD.Models.fourth_vertex

end DLP.PaperD
end

-- END CHECK
