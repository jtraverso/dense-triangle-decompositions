import AuditCut
import R14ModFourIndex

/- Stable names for Paper E. The original statements remain available. -/
namespace PaperE

alias enumeration := DLP.PaperD.Below.enumeration_below_three_quarters
alias divisible_count := DLP.PaperD.Below.candidate_II
alias installation := DLP.PaperD.Below.cut_installation
alias upper_bound := DLP.PaperD.Below.cut_upper

end PaperE

set_option pp.fullNames true

#check PaperE.enumeration
#check PaperE.divisible_count
#check PaperE.installation
#check PaperE.upper_bound

#print axioms DLP.PaperD.Below.restrict_regular
#print axioms DLP.PaperD.Below.cut_box
#print axioms DLP.PaperD.Below.supply
#print axioms DLP.PaperD.Below.cut_optimum
#print axioms DLP.PaperD.Below.cut_sparse_deletion_normalized_entropy_stability
#print axioms DLP.PaperD.Below.enumeration_of_cut
#print axioms DLP.PaperD.Below.Slots.matched_of_cut
#print axioms DLP.PaperD.Below.retained_certificate
#print axioms DLP.PaperD.Below.close_implies_cut
#print axioms DLP.PaperD.Below.enlarged_degree
#print axioms DLP.PaperD.Below.enlarged_nonextremal
#print axioms DLP.PaperD.Below.clean_configuration
#print axioms DLP.PaperD.Below.enumeration_from_install
#print axioms DLP.PaperD.Below.robust_configs
#print axioms DLP.PaperD.Below.private_configs
#print axioms DLP.PaperD.Below.usable_of_cfg
#print axioms DLP.PaperD.Below.Hinge.single
#print axioms DLP.PaperD.Below.permitted_hinges
#print axioms DLP.PaperD.Below.physical_hinges
#print axioms DLP.PaperD.Below.Rooted.root_absorber
#print axioms DLP.PaperD.Below.Rooted.apex_and_move
#print axioms DLP.PaperD.Below.Rooted.certificate_absorber
#print axioms DLP.PaperD.Below.retained_geometry
#print axioms DLP.PaperD.Below.absorb_in_slice
#print axioms DLP.PaperD.Below.piece_supply
#print axioms DLP.PaperD.Below.simultaneous
#print axioms DLP.PaperD.Below.cycle_piece
#print axioms DLP.Round11.route_refined_catalogue_edges_cut
#print axioms DLP.PaperD.Below.route_sparse
#print axioms DLP.PaperD.Below.cut_divisible
#print axioms DLP.PaperD.Below.install_cut
#print axioms DLP.PaperD.Below.cut_installation
#print axioms DLP.PaperD.Below.enumeration_below_three_quarters
#print axioms DLP.PaperD.Below.candidate_II
#print axioms NashWilliams18.theorem_2_6
#print axioms NashWilliams18.lemma_14_4_configs
#print axioms DLP.PaperD.Below.regular_of_cut
#print axioms DLP.PaperD.Below.certificate_of_cut
#print axioms DLP.PaperD.Below.cut_upper
#print axioms DLP.Round11.ordinary_refined_catalogue_complete
#print axioms RefinedAbsorption.Original2024.theorem_1_7_two_le
#print axioms PaperE.enumeration
#print axioms PaperE.divisible_count
#print axioms PaperE.installation
#print axioms PaperE.upper_bound

noncomputable section
open Classical Finset SimpleGraph TypedTriangle DLP DLP.PaperD.Below
open NashWilliams18 NashWilliams18.ParityFill PartitionedTriangleAbsorption.BlowupB PartitionedTriangleAbsorption.OnePart
namespace PaperE
set_option maxHeartbeats 3600000
variable {V : Type} [Fintype V]

/-- The two permitted partitions that witness a signed replacement. -/
def Replacement (C : DLP.Complex V) (T : Finset V) : Prop :=
  ∃ P N : Finset (Finset V), P ⊆ C.faces ∧ N ⊆ C.faces ∧
    P.card ≤ 6 ∧ N.card ≤ 5 ∧
    ind (triEdges T) = (∑ U ∈ P, ind (triEdges U)) - ∑ U ∈ N, ind (triEdges U)

private theorem partition_sum {C : DLP.Complex V} {J : Finset (Sym2 V)}
    {D : Finset (Finset V)}
    (hD : IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) J D) :
    D ⊆ C.faces ∧ J.card = D.card * 3 ∧ ind J = ∑ T ∈ D, ind (triEdges T) := by
  have hs : D ⊆ C.faces := fun T h => (TypedEncoding.isAllowed_iff C T).mp (hD.1 T h)
  refine ⟨hs, ?_, ?_⟩
  · calc
      J.card = (D.biUnion triEdges).card := congrArg Finset.card hD.2.2.symm
      _ = ∑ T ∈ D, (triEdges T).card := card_biUnion hD.2.1
      _ = ∑ _T ∈ D, 3 := sum_congr rfl fun T h => card_triEdges_three (C.face_valid T (hs h)).card_eq
      _ = _ := by simp
  · funext e
    simp only [Finset.sum_apply, ind]
    by_cases he : e ∈ J
    · obtain ⟨T, hT, heT⟩ := hD.exists_mem he
      rw [ite_eq_left he, Finset.sum_eq_single T]
      · simp [heT]
      · intro T' hT' hne
        rw [ite_eq_right]; intro h'; exact hne (hD.unique hT' hT h' heT)
      · intro h; exact absurd hT h
    · rw [ite_eq_right he]; symm
      apply Finset.sum_eq_zero
      intro T hT
      rw [ite_eq_right]; intro h'; exact he (hD.subset hT h')

private theorem replace_of_hinge {C : DLP.Complex V} {T U : Finset V} {B : Finset (Sym2 V)}
    (ht : C.graph.IsNClique 3 T) (hu : U ∈ C.faces)
    (hi : (triEdges T ∩ triEdges U).card = 1)
    (hg : Hinge C T U B) (hb : B.card ≤ 13) : Replacement C T := by
  obtain ⟨hd,⟨N,hN⟩,⟨P,hP⟩⟩ := hg.single hu
  obtain ⟨sp,cp,ep⟩ := partition_sum hP
  obtain ⟨sn,cn,en⟩ := partition_sum hN
  have ht3 := card_triEdges_three ht.card_eq
  have hu3 := card_triEdges_three (C.face_valid U hu).card_eq
  have he := card_sdiff_add_card_inter (triEdges U) (triEdges T)
  rw [inter_comm,hi] at he
  have hb' := card_union_le B (triEdges U \ triEdges T)
  rw [card_union_of_disjoint hd] at cp
  rw [ind_union_of_disjoint hd,en] at ep
  exact ⟨P,N,sp,sn,by omega,by omega,by rw [← ep]; abel⟩

theorem replacement_eleven {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] (C : DLP.Complex V) {d η : ℝ},
      N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
      ∀ T, C.graph.IsNClique 3 T → Replacement C T := by
  obtain ⟨h,hh,hs,N,hN⟩ := permitted_hinges hr hr'
  refine ⟨h,hh,max N 16,?_⟩
  intro V _ C d η hn hd hd' he hc T ht
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp ht.card_eq
  have hadj := (is3Clique_triple_iff.mp ht).1
  have hn' : 16 ≤ C.order := by
    unfold DLP.Complex.order
    exact_mod_cast (le_max_right N 16).trans hn
  have hlt : ({a,b,c} : Finset V).card < (C.link a b).card := by
    rw [ht.card_eq]
    have hq : (1/4 : ℝ) ≤ 1-2*d-η := by linarith
    have hx := (mul_le_mul_of_nonneg_right hq C.order_nonneg).trans (C.link_card_lower hd hadj)
    exact_mod_cast (show (3:ℝ) < (C.link a b).card by linarith)
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hu : {a,b,x} ∈ C.faces := C.mem_link.mp hx
  have hu' := C.face_valid _ hu
  have hi := (root_diff hab hac hbc (show a ≠ x from fun e => hx' (by simp [e]))
    (show b ≠ x from fun e => hx' (by simp [e])) (show c ≠ x from fun e => hx' (by simp [e]))).2
  have h1 : (triEdges ({a,b,c} : Finset V) ∩ triEdges {a,b,x}).card = 1 := by
    rw [hi,card_singleton]
  obtain ⟨B,hB,hsize,_⟩ := hN V C ((le_max_left _ _).trans hn) hd hd' he hc _ _ ht hu' h1
    ⊥ ∅ (by intro w; simp [mul_nonneg hh.le C.order_nonneg])
    (by simp only [card_empty,Nat.cast_zero]; exact mul_nonneg (by positivity) C.order_nonneg)
  exact replace_of_hinge ht hu h1 hB hsize

/-- Integer demand vectors are extended by zero outside the graph. -/
theorem signed_cost {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] (C : DLP.Complex V) {d η : ℝ},
      N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
      ∀ f : Sym2 V → ℤ, Round15.OrdinaryArithmetic C.graph f →
        ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℤ) (P Q : ι → Finset (Finset V)),
          (∀ i, P i ⊆ C.faces ∧ Q i ⊆ C.faces) ∧
          f = (∑ i, c i • ((∑ T ∈ P i, ind (triEdges T)) - ∑ T ∈ Q i, ind (triEdges T))) ∧
          ∑ i, |c i| * ((P i).card + (Q i).card : ℤ) ≤ 184151 * l1 f := by
  obtain ⟨r,hr₀,N,hN⟩ := replacement_eleven hr hr'
  let h := min r (ρ^2/1000000000)
  have hh : 0 < h := lt_min hr₀ (by positivity)
  have hs : h ≤ ρ^2/1000000000 := min_le_right _ _
  refine ⟨h,hh,max N 1,?_⟩
  intro V _ C d η hn hd hd' he hc f hf
  have hn₀ : 0 < Fintype.card V := (le_max_right N 1).trans hn
  have hpos : 0 < C.order := Nat.cast_pos.mpr hn₀
  have hhyp : NonextHyp C.graph (ρ/2) (4*h) := by
    refine ⟨by positivity,by linarith,by positivity,hn₀,by nlinarith [sq_nonneg ρ],?_,?_⟩
    · intro u
      have hdeg := hd.degree u
      have heq : C.nbrs u = C.graph.neighborFinset u := by ext; simp
      unfold DLP.Complex.degree at hdeg
      rw [heq,card_neighborFinset_eq_degree] at hdeg
      have hc' := mul_le_mul_of_nonneg_right (show 3/4-4*h ≤ 1-d by linarith) hpos.le
      unfold DLP.Complex.order at hdeg hc'
      linarith
    · rintro ⟨_,S,hS⟩
      have hlt : (cutSize C.graph S : ℝ) < (1-ρ/2)*C.order^2/4 := by
        refine (hc S).trans_lt ?_
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (by positivity)) (by norm_num)
      apply hlt.not_ge
      unfold NashWilliams18.cutSize DLP.Complex.order
      convert hS using 3
  obtain ⟨ι,fi,T,c,⟨hT,hw⟩,budget⟩ := signed_certificate hhyp f
    (fun j hj => Classical.byContradiction fun h => hj (hf.1 j h))
    (fun v => even_iff_two_dvd.mp (hf.2.1 v)) hf.2.2
  have hfit : h ≤ r := min_le_left _ _
  have hrep := hN V C ((le_max_left _ _).trans hn) hd (by linarith) (he.trans hfit) hc
  have hsum : f = ∑ j, c j • ind (triEdges (T j)) := by
    funext e
    rw [hw]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun j _ => by rw [edges_agree]; rfl
  choose P Q hp hq cp cq eq using fun i => hrep _ (hT i).1
  refine ⟨ι,fi,c,P,Q,fun i => ⟨hp i,hq i⟩,?_,?_⟩
  · exact hsum.trans (sum_congr rfl fun i _ => by rw [eq i])
  · calc
      _ ≤ ∑ i, |c i| * 11 := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by have := cp i; have := cq i; omega) (abs_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; linarith only [budget]

/-- Corollary 5.4. Membership in the permitted lattice is precisely
ordinary divisibility, including for demands with negative coordinates. -/
theorem lattice_iff {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] (C : DLP.Complex V) {d η : ℝ},
      N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
      ∀ f : Sym2 V → ℤ, f ∈ Trades.faceLattice C.faces ↔ Round15.OrdinaryArithmetic C.graph f := by
  obtain ⟨h,hh,N,hN⟩ := signed_cost hr hr'
  refine ⟨h,hh,N,?_⟩
  intro V _ C d η hn hd hd' he hc f
  constructor
  · intro hf
    apply Round14.ordinary_span_arithmetic C
    have inc : Trades.faceLattice C.faces ≤ Trades.faceLattice (C.graph.cliqueFinset 3) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨T,hT,rfl⟩
      exact Submodule.subset_span ⟨T,mem_cliqueFinset_iff.mpr (C.face_valid T hT),rfl⟩
    exact inc hf
  intro hf
  obtain ⟨ι,fi,c,P,Q,hs,hsum,_⟩ := hN V C hn hd hd' he hc f hf
  rw [hsum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun T hT => Submodule.subset_span ⟨T,(hs i).1 hT,rfl⟩)
    (Submodule.sum_mem _ fun T hT => Submodule.subset_span ⟨T,(hs i).2 hT,rfl⟩)

open DLP.ComplexIncidence DLP.R10 DLP.Round8 DLP.Round16

/-- Theorem 1.1. The upper constant is chosen before the exponent, even
for nondivisible graphs. Both maxima have the same value by optimality. -/
theorem theorem_1_1 :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ ξ η U : ℝ, 0 < ξ ∧ 0 < η ∧ 0 < U ∧ ∀ s : ℝ, 0 < s → s < 1/24 →
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : DLP.Complex (Fin n)), N ≤ n →
      (∀ u, (3/4-ξ)*C.order ≤ C.degree u) →
      (∀ S, (cutSize C.graph S : ℝ) ≤ (1-ρ)*C.order^2/4) →
      (∀ u v, C.graph.Adj u v → ((C.missing u v).card : ℝ) ≤ η*C.order) →
      ∃ x : Face C → ℝ,
        (∀ T, 0 < x T) ∧ (∀ e, ∑ T, unorderedMatrix C e T*x T = 1) ∧
        (∀ y : Face C → ℝ, (∀ T, 0 ≤ y T) →
          (∀ e, ∑ T, unorderedMatrix C e T*y T = 1) →
          (∑ T, Real.negMulLog (y T)) ≤ ∑ T, Real.negMulLog (x T)) ∧
        let S := ∑ T, Real.negMulLog (x T)
        let m := (C.graph.edgeFinset.card : ℝ)
        ((exactDesigns C).card : ℝ) ≤ Real.exp (S-(2/3:ℝ)*m+U*C.order^(3/2 : ℝ)) ∧
        (DLP.PaperD.Div3 (edges (TypedEncoding.host C)) →
          (exactDesigns C).Nonempty ∧
          |Real.log (exactDesigns C).card-(S-(2/3:ℝ)*m)| ≤ K*C.order^(2-s)) := by
  obtain ⟨ρ₀,h₀,main⟩ := enumeration_below_three_quarters
  refine ⟨ρ₀,h₀,?_⟩
  intro ρ hr hr'
  obtain ⟨h,hh,all_s⟩ := main ρ hr hr'
  obtain ⟨U,hU,N₁,upper⟩ := all_s (1/48) (by norm_num) (by norm_num)
  refine ⟨h,h,U,hh,hh,hU,?_⟩
  intro s hs hs'
  obtain ⟨K,hK,N₂,both⟩ := all_s s hs hs'
  refine ⟨K,hK,max N₁ N₂,?_⟩
  intro n C hn hd hc hm
  have dense : C.Dense (1/4+h) h :=
    ⟨by rw [show 1-(1/4+h) = 3/4-h by ring]; exact hd,hm⟩
  obtain ⟨x,hx,hl,ho,hu,_⟩ := upper n C ((le_max_left _ _).trans hn) dense
    (by positivity) hh.le le_rfl le_rfl hc
  obtain ⟨y,hy,hyL,hyO,_,hc'⟩ := both n C ((le_max_right _ _).trans hn) dense
    (by positivity) hh.le le_rfl le_rfl hc
  refine ⟨x,hx,hl,ho,hu,?_⟩
  have eq := le_antisymm (ho y (fun t => (hy t).le) hyL) (hyO x (fun t => (hx t).le) hl)
  rw [eq] at hc'
  exact hc'
end PaperE
end
#print axioms PaperE.replacement_eleven
#print axioms PaperE.signed_cost
#print axioms PaperE.lattice_iff
#print axioms PaperE.theorem_1_1

noncomputable section
open Classical Finset SimpleGraph DLP TypedTriangle DLP.PaperD.Below DLP.R10
open DLP.Round8 DLP.Round11 DLP.Round16 DLP.ComplexIncidence NashWilliams18
open Pseudorandom DLP.Published.Lee PartitionedTriangleAbsorption.BlowupB PartitionedTriangleAbsorption.OnePart
namespace PaperE
set_option maxHeartbeats 4500000

/-- The three hypotheses in (2), with degree loss d and face loss h. -/
def Conditions {V : Type} [Fintype V] (C : DLP.Complex V) (ρ d h : ℝ) : Prop :=
  (∀ u, (3/4-d)*C.order ≤ C.degree u) ∧ cutBound C ρ ∧
  ∀ u v, C.graph.Adj u v → ((C.missing u v).card : ℝ) ≤ h*C.order

theorem Conditions.dense {V : Type} [Fintype V] {C : DLP.Complex V} {ρ d h : ℝ}
    (c : Conditions C ρ d h) : C.Dense (1/4+d) h :=
  ⟨by rw [show (1:ℝ)-(1/4+d)=3/4-d by ring]; exact c.1,c.2.2⟩

theorem proposition_1_2 :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ h : ℝ, 0 < h ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1/4 →
    ∃ U : ℝ, 0 < U ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : DLP.Complex (Fin n)),
      N ≤ n → Conditions C ρ h h → ∀ X ⊆ C.graph.edgeFinset,
      (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ 2*C.order^(1-ζ)) →
      ∃ A : Finset (Sym2 (Fin n)), A ⊆ C.graph.edgeFinset \ X ∧
        (∀ v, (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ U*C.order^(1-ζ)) ∧
        ∀ R ⊆ X, DLP.PaperD.Div3 R →
          ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F := by
  obtain ⟨r,hr,H⟩ := installation
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ'
  obtain ⟨h,hh,hI⟩ := H ρ hρ hρ'
  refine ⟨h,hh,?_⟩
  intro ζ hζ hζ'
  obtain ⟨U,hU,N,hN⟩ := hI ζ hζ hζ'
  refine ⟨U,hU,N,?_⟩
  intro n C hn hc X hx hd
  have Hc := hc.dense
  have he : edges (TypedEncoding.host C) = C.graph.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp only [TypedTriangle.edges,mem_filter,mem_univ,true_and,mem_edgeFinset,mem_edgeSet]; rfl
  have dc : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  have dd : C.Dense (1/4+h) h := by rw [dc]; exact Hc
  have cc : cutBound C ρ := by rw [dc]; exact hc.2.1
  obtain ⟨A,hA,hdis,hb,ha⟩ := hN n C hn dd (by positivity) hh.le le_rfl le_rfl cc X hx hd
  rw [he] at hA
  exact ⟨A,fun _ e => mem_sdiff.mpr ⟨hA e,disjoint_left.mp hdis.symm e⟩,hb,ha⟩

def UnitOpt {V : Type} [Fintype V] (C : DLP.Complex V) (x : Face C → ℝ) : Prop :=
  (∀ t, 0 < x t) ∧ (∀ e, ∑ t, unorderedMatrix C e t*x t = 1) ∧
  ∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) → (∀ e, ∑ t, unorderedMatrix C e t*y t = 1) →
    (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)

theorem lemma_2_1 :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ h τ c K : ℝ, 0 < h ∧ h ≤ 1/4096 ∧ 0 < τ ∧ 0 < c ∧ 0 < K ∧
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (C : DLP.Complex V),
      N ≤ Fintype.card V → Conditions C ρ (2*h) h →
      ∀ z : UnorderedEdge C → ℝ, (∀ e, |z e-1| ≤ τ) →
      ∃ w : Face C → ℝ, (∀ e, ∑ t, unorderedMatrix C e t*w t = z e) ∧
        ∀ t, c/C.order ≤ w t ∧ w t ≤ K/C.order := by
  obtain ⟨r,hr,H⟩ := supply
  refine ⟨r,hr,?_⟩
  intro ρ hp hp'
  obtain ⟨h,hh,hs,N,hN⟩ := H ρ hp hp'
  let τ := h^3/2160
  have ht : 0 < τ := by unfold τ; positivity
  refine ⟨h,τ,h/18,9/h+h/18,hh,hs,ht,by positivity,by positivity,max N 1,?_⟩
  intro V _ C hn hc z hz
  have hn' : 0 < C.order := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
  have Hq := hN C ((le_max_left _ _).trans hn) hc.dense le_rfl le_rfl hc.2.1 hh le_rfl
  obtain ⟨x,hx,hxl⟩ := Hq.seed
  obtain ⟨y,hy,hyl⟩ := Hq.repair (fun e => (z e-1)/τ) (fun e => by
    rw [abs_div,abs_of_pos ht]; exact (div_le_iff₀ ht).mpr (by simpa using hz e))
  refine ⟨fun t => x t+τ*y t,?_,?_⟩
  · intro e
    simp only [mul_add,sum_add_distrib,hxl,mul_left_comm (unorderedMatrix C e _) τ,← mul_sum,hyl]
    field_simp
    ring
  · intro t
    have hb := mul_le_mul_of_nonneg_left (hy t) ht.le
    rw [show τ*(120/(h^2*C.order)) = (h/18)/C.order by unfold τ; field_simp; ring,
      ← abs_of_pos ht,← abs_mul] at hb
    have hl := (hx t).1
    rw [show 1/((9/h)*C.order) = 2*((h/18)/C.order) by field_simp; ring] at hl
    rw [add_div]
    constructor <;> linarith only [hl,(hx t).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem lemma_3_1 :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ h B c K : ℝ, 0 < h ∧ h ≤ 1/4096 ∧ 0 < c ∧ 0 < K ∧
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (C : DLP.Complex V),
      N ≤ Fintype.card V → Conditions C ρ (2*h) h →
      ∃ (x : Face C → ℝ) (p : UnorderedEdge C → ℝ), UnitOpt C x ∧
        (∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) → (∀ e, ∑ t, unorderedMatrix C e t*y t = 1) →
          (∑ t, Real.negMulLog (x t)) ≤ ∑ t, Real.negMulLog (y t) → x=y) ∧
        (∀ t, Real.log (C.order*x t) = ∑ e, unorderedMatrix C e t*p e) ∧
        (∀ e, |p e| ≤ B) ∧ ∀ t, c/C.order ≤ x t ∧ x t ≤ K/C.order := by
  obtain ⟨r,hr,H⟩ := supply
  refine ⟨r,hr,?_⟩
  intro ρ hp hp'
  obtain ⟨h,hh,hs,N,hN⟩ := H ρ hp hp'
  let U := below_uniformPotentialBound (9/h) (globalPotentialFactor h)
  refine ⟨h,2*U,Real.exp (-6*U),Real.exp (3*U),hh,hs,Real.exp_pos _,Real.exp_pos _,max N 1,?_⟩
  intro V _ C hn hc
  have hV : 0 < Fintype.card V := (le_max_right N 1).trans hn
  have hn' : 0 < C.order := Nat.cast_pos.mpr hV
  have hq := hN C ((le_max_left _ _).trans hn) hc.dense le_rfl le_rfl hc.2.1 hh le_rfl
  obtain ⟨x,p,hl,ho,hg,hb,hp⟩ := cut_optimum C hc.dense hh.le hh (by linarith) hV (by linarith) hq
  have hx (t) := (div_pos (Real.exp_pos _) hn').trans_le (hb t).1
  refine ⟨x,p,⟨hx,hl,ho⟩,?_,hg,hp,hb⟩
  intro y hy hy' hxy
  exact entropy_maximizer_unique _ x y (fun t => (hx t).le) hy hl hy' hxy (ho y hy hy') ho



/-- A uniform linear deletion window, hence in particular every d=o(n). -/
theorem lemma_3_2 :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ h ε L : ℝ, 0 < h ∧ h ≤ 1/4096 ∧ 0 < ε ∧ 0 < L ∧
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (C : DLP.Complex V),
    N ≤ Fintype.card V → Conditions C ρ h h →
    ∀ (D : Finset (Sym2 V)) (d : ℝ), 0 ≤ d → d ≤ ε*C.order →
      (∀ v, ((D.filter (fun e => v ∈ e)).card : ℝ) ≤ d) →
      let J := restrictGraph C (C.graph.deleteEdges (D : Set (Sym2 V)))
      ∃ (x : Face C → ℝ) (y : Face J → ℝ), UnitOpt C x ∧ UnitOpt J y ∧
        ((∑ t, Real.negMulLog (x t)) - (C.graph.edgeFinset.card : ℝ)/3*Real.log C.order) -
        ((∑ t, Real.negMulLog (y t)) - (J.graph.edgeFinset.card : ℝ)/3*Real.log C.order) ≤
          L*C.order*d := by
  obtain ⟨r,hr,H⟩ := supply
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ'
  obtain ⟨σ,hσ,hs,N,sup⟩ := H ρ hρ hρ'
  let p := below_uniformPotentialBound (9/σ) (globalPotentialFactor σ)
  let K := max (Real.exp (6*p)) (max 1 (Real.exp (3*p)))
  let P := 2*|p|
  let L := (P+2/3)/2+K/3+480*K/σ^2
  have hK : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  refine ⟨σ,min (σ/2) (σ^2/(1920*K^2)),2*L,hσ,hs,by positivity,
    by dsimp only [L]; positivity,max N 1,?_⟩
  intro V _ C hn hc D d hd hd' hdel J
  have hFin : 0 < Fintype.card V := (le_max_right N 1).trans hn
  have hn₀ : 0 < C.order := Nat.cast_pos.mpr hFin
  have hN := (le_max_left N 1).trans hn
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hFin
  obtain ⟨hG,hF,_,hNLoss,hFLoss⟩ := reserve_deletion_geometry C D hdel
  have hδ' : d/C.order ≤ σ/2 := (div_le_iff₀ hn₀).mpr
    (hd'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn₀.le))
  have hRepair : 480*K*(2*d+0)/(σ^2*C.order^2) < 1/(K*C.order) := by
    have hh := hd'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn₀.le)
    have heq : 480*K*(2*((σ^2/(1920*K^2))*C.order)+0)/(σ^2*C.order^2) =
        1/(2*(K*C.order)) := by field_simp; ring
    have hh' : 480*K*(2*d+0)/(σ^2*C.order^2) ≤ 1/(2*(K*C.order)) := by
      rw [← heq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith only [hh]) (by positivity)) (by positivity)
    exact hh'.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by nlinarith only [mul_pos hK₀ hn₀]))
  have hJD : J.Dense (1/4+σ+d/C.order) σ := by
    simpa only [zero_div,add_zero] using (sparse_deletion_geometry C J u hc.dense hG hNLoss hFLoss).1
  have hQC := sup C hN hc.dense (by linarith) le_rfl hc.2.1 hσ le_rfl
  have hQJ := sup J hN hJD (by linarith) le_rfl
    (cut_mono C J.graph hG hc.2.1) (half_pos hσ) (by linarith)
  obtain ⟨w,q,hwLoad,hwOpt,hwG,hwCap,hq⟩ := cut_optimum
    C hc.dense hσ.le hσ (by linarith) hFin (by linarith) hQC
  obtain ⟨y,r,hyLoad,hyOpt,_,hyCap,_⟩ := cut_optimum
    J hJD hσ.le (half_pos hσ) (by linarith) hFin (by linarith) hQJ
  have hy (T : Face J) : 0 < y T := (div_pos (Real.exp_pos _) hn₀).trans_le (hyCap T).1
  have hw (T : Face C) : 1/(K*C.order) ≤ w T ∧ w T ≤ K/C.order := by
    have hK₁ : Real.exp (6*p) ≤ K := le_max_left _ _
    have hK₂ : Real.exp (3*p) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨?_,(hwCap T).2.trans (div_le_div_of_nonneg_right hK₂ hn₀.le)⟩
    calc
      _ = (1/K)/C.order := by ring
      _ ≤ Real.exp (-(6*p))/C.order := div_le_div_of_nonneg_right
        (by rw [Real.exp_neg,← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) hK₁) hn₀.le
      _ ≤ _ := by simpa only [p,neg_mul] using (hwCap T).1
  have hp (e : UnorderedEdge C) : |q e| ≤ P :=
    (hq e).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hst := cut_sparse_deletion_normalized_entropy_stability C J hc.dense (by positivity) hσ.le hσ
    (by linarith) hFin hK hP hQJ hG hF hd (le_refl 0) hNLoss hFLoss
    (by simpa only [zero_div,add_zero] using hδ') hRepair w q hw hp hwLoad hwG y hy hyLoad hyOpt
  refine ⟨w,y,⟨fun t => (div_pos (Real.exp_pos _) hn₀).trans_le (hwCap t).1,hwLoad,hwOpt⟩,
    ⟨hy,hyLoad,hyOpt⟩,?_⟩
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,
    unit_load_face_mass C w hwLoad,unit_load_face_mass J y hyLoad] at hst
  dsimp only [L]
  linarith only [(abs_le.mp hst).1]

open NashWilliams18.ParityFill

theorem lemma_4_1 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α ε : ℝ} (ha : 0 < α) (ha' : α ≤ 1) (he : 0 ≤ 10^6*ε) (he' : 10^6*ε ≤ α^2)
    (hd : ∀ v, (3/4-ε)*(Fintype.card V : ℝ) ≤ G.degree v)
    (hc : ∀ S, (cutSize G S : ℝ) < (1-α)*(Fintype.card V : ℝ)^2/4)
    (P : Finset (Sym2 V)) (hs : P ⊆ G.edgeFinset) (hp : DLP.PaperD.Div3 P) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → Finset V) (s : ι → ℤ),
      Fintype.card ι ≤ 16741*P.card ∧ (∀ i, G.IsNClique 3 (T i)) ∧
      (∀ i, s i = -1 ∨ s i = 1) ∧
      ∀ e, (if e ∈ P then (1:ℤ) else 0) = ∑ i, if e ∈ triEdges (T i) then s i else 0 := by
  have hn : 0 < Fintype.card V := by
    by_contra! h
    have h0 := Nat.eq_zero_of_le_zero h
    have := hc ∅
    rw [h0] at this
    simp at this
    exact (Nat.cast_nonneg _).not_gt this
  have H : NonextHyp G α ε := by
    refine ⟨ha,ha',by linarith,hn,by linarith,fun v => by linarith [hd v],?_⟩
    rintro ⟨_,S,hS⟩
    exact (hc S).not_ge hS
  obtain ⟨I,fi,t,c,⟨ht,hid⟩,hcost⟩ := signed_certificate_edgeSet H P
    (fun e h => mem_edgeFinset.mp (hs h)) ⟨hp.1,fun v => even_iff_two_dvd.mpr (hp.2 v)⟩
  refine ⟨Slots.Occ c,inferInstance,fun i => t i.1,fun i => if 0 < c i.1 then 1 else -1,
    ?_,fun i => (ht i.1).1,fun i => by by_cases hi : 0 < c i.1 <;> simp [hi],?_⟩
  · simp only [Slots.Occ,Fintype.card_sigma,Fintype.card_fin]
    have h : ((∑ j, (c j).natAbs : ℕ) : ℤ) ≤ 16741 * (P.card : ℤ) := by
      rw [Nat.cast_sum]
      simpa only [Int.natCast_natAbs] using hcost
    exact_mod_cast h
  · intro e
    have h := hid e
    simp only [indZ,edges_agree] at h
    change (if e ∈ P then (1:ℤ) else 0) = _
    rw [h]
    simp only [Fintype.sum_sigma]
    apply sum_congr rfl
    intro j _
    by_cases hx : e ∈ triEdges (t j)
    · by_cases hy : 0 < c j
      · simp [hx,hy,abs_of_pos hy]
      · simp [hx,hy,abs_of_nonpos (not_lt.mp hy)]
    · simp [hx]

alias proposition_5_1 := NashWilliams18.lemma_14_4_configs

/-- Every triangle through a new vertex on these eight vertices is permitted.
In particular this includes every entry of both partitions in Table 1. -/
theorem lemma_5_2 {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] (C : DLP.Complex V),
        N ≤ Fintype.card V → Conditions C ρ h h →
        ∀ a b c x : V, Function.Injective ![a,b,c,x] →
          C.graph.Adj a b → C.graph.Adj a c → C.graph.Adj b c →
          C.graph.Adj a x → C.graph.Adj b x →
        ∀ (Q : SimpleGraph V) (Z : Finset V),
          (∀ w, ((Q.neighborFinset w).card : ℝ) ≤ h*C.order) →
          (Z.card : ℝ) ≤ 2*h*C.order →
          ∃ p : Fin 4 → V,
            (IsCfg mH1 C.graph a b c x (pack p) ∨
             IsCfg mH2 C.graph a b c x (pack p) ∨
             IsCfg mH2 C.graph b a c x (pack p)) ∧
            let U := ({a,b,c,x} : Finset V) ∪ univ.image p
            (∀ i, p i ∉ Z) ∧
            (∀ i, ∀ u ∈ U, ¬Q.Adj u (p i)) ∧
            ∀ i, ∀ u ∈ U, ∀ v ∈ U, C.graph.IsNClique 3 {u,v,p i} → C.Tri u v (p i) := by
  obtain ⟨h,hh,_,N,H⟩ := private_configs hr hr'
  refine ⟨h,hh,N,?_⟩
  intro V _ C hn hc a b c x hi hab hac hbc hax hbx Q Z hQ hZ
  obtain ⟨p,hp,hcfg⟩ := H V C hn hc.dense le_rfl le_rfl hc.2.1 a b c x hi
    hab hac hbc hax hbx Q Z hQ hZ
  refine ⟨p,hcfg,hp.fresh,?_,?_⟩
  · intro i u hu ha
    exact hp.free i u (mem_pool hu ha.ne) ha
  intro i u hu v hv hT
  obtain ⟨h₁,h₂,h₃⟩ := is3Clique_triple_iff.mp hT
  exact hp.allowed i u (mem_pool hu h₂.ne) v (mem_pool hv h₃.ne) h₁ h₂ h₃



theorem lemma_5_3 {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ ∃ N M : ℕ, ∀ (V : Type) [Fintype V] (C : DLP.Complex V),
    N ≤ Fintype.card V → Conditions C ρ h h →
    ∀ P ⊆ C.graph.edgeFinset, DLP.PaperD.Div3 P → P.card ≤ 12 →
    ∀ (Z : Finset V) (Q : SimpleGraph V) [DecidableRel Q.Adj],
    (Z.card : ℝ) ≤ h*C.order → (∀ v, (Q.degree v : ℝ) ≤ h*C.order/2) →
    ∃ A : Finset (Sym2 V), A.card ≤ M ∧ Disjoint A (P ∪ Q.edgeFinset) ∧
      (∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) A F) ∧
      (∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ P) F) ∧
      ∀ e ∈ A, ∀ v ∈ e, v ∈ Z → ∃ f ∈ P, v ∈ f := by
  obtain ⟨r,hpos,_,N,H⟩ := piece_supply hr hr'
  refine ⟨r/2,half_pos hpos,N,DLP.PaperD.Below.size,?_⟩
  intro V _ C hn hc P hP hdiv hsize Z Q _ hz hq
  let b := ⌊r/2*C.order/2⌋₊
  have hb : ∀ v, (Q.neighborFinset v).card ≤ b := fun v => by
    rw [card_neighborFinset_eq_degree]
    exact Nat.le_floor (hq v)
  have hsum : (Z.card : ℝ)+b ≤ r*C.order := by
    have hle : (b:ℝ) ≤ r/2*C.order/2 := Nat.floor_le (by have := C.order_nonneg; positivity)
    linarith [mul_nonneg hpos.le C.order_nonneg]
  obtain ⟨A,ha,hd,⟨hp,h₁,h₂⟩,hf⟩ := H V C hn hc.dense (by linarith) (by linarith) hc.2.1
    P hsize hP hdiv Q b Z hb hsum
  refine ⟨A,ha,disjoint_union_right.mpr ⟨hp,hd⟩,h₁,h₂,?_⟩
  intro e he v hv hz'
  have h := (hf e he v hv).resolve_right (not_not.mpr hz')
  simpa [TypedTriangle.support] using h

theorem corollary_5_4 {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V] (C : DLP.Complex V),
      N ≤ Fintype.card V → Conditions C ρ h h →
      ∀ f : Sym2 V → ℤ,
      (f ∈ Trades.faceLattice C.faces ↔ Round15.OrdinaryArithmetic C.graph f) ∧
      (Round15.OrdinaryArithmetic C.graph f →
        ∃ w : Face C → ℤ,
          f = (∑ T, w T • ind (triEdges T.val)) ∧
          ∑ T, |w T| ≤ 184151 * l1 f) := by
  obtain ⟨a,ha,N,H⟩ := lattice_iff hr hr'
  obtain ⟨b,hb,M,G⟩ := signed_cost hr hr'
  refine ⟨min a b,lt_min ha hb,max N M,?_⟩
  intro V _ C hn hc f
  refine ⟨H V C ((le_max_left _ _).trans hn) hc.dense (by linarith [min_le_left a b])
    (min_le_left _ _) hc.2.1 f,?_⟩
  intro hf
  obtain ⟨ι,fi,c,P,Q,hs,he,hcost⟩ := G V C ((le_max_right _ _).trans hn) hc.dense
    (by linarith [min_le_right a b]) (min_le_right _ _) hc.2.1 f hf
  let u := fun (i : ι) (T : Face C) =>
    (if T.val ∈ P i then c i else 0) - (if T.val ∈ Q i then c i else 0)
  have pick (S : Finset (Finset V)) (hS : S ⊆ C.faces) (z : ℤ) :
      (∑ T : Face C, (if T.val ∈ S then z else 0) • ind (triEdges T.val)) =
        z • ∑ T ∈ S, ind (triEdges T) := by
    simp only [ite_smul,zero_smul,← sum_filter,smul_sum]
    apply sum_bij (fun T _ => T.val)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun T h => ⟨⟨T,hS h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · exact fun _ _ => rfl
  have weight (S : Finset (Finset V)) (hS : S ⊆ C.faces) (z : ℤ) :
      (∑ T : Face C, |if T.val ∈ S then z else 0|) = |z| * S.card := by
    have hcard : (univ.filter (fun T : Face C => T.val ∈ S)).card = S.card := by
      apply card_bij (fun T _ => T.val)
      · exact fun _ h => (mem_filter.mp h).2
      · exact fun _ _ _ _ h => Subtype.ext h
      · exact fun T h => ⟨⟨T,hS h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    simp only [apply_ite abs,abs_zero,← sum_filter,sum_const,hcard,nsmul_eq_mul,mul_comm]
  refine ⟨fun T => ∑ i, u i T,?_,?_⟩
  · simp only [sum_smul]
    rw [sum_comm,he]
    apply sum_congr rfl
    intro i _
    simp only [u,sub_smul,sum_sub_distrib,pick _ (hs i).1,pick _ (hs i).2,smul_sub]
  calc
    _ ≤ ∑ T : Face C, ∑ i, |u i T| := sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_comm]
      apply le_trans _ hcost
      apply sum_le_sum
      intro i _
      refine (sum_le_sum (fun (T : Face C) (_ : T ∈ univ) =>
        abs_sub (if T.val ∈ P i then c i else 0) (if T.val ∈ Q i then c i else 0))).trans ?_
      rw [sum_add_distrib,weight _ (hs i).1,weight _ (hs i).2,mul_add]

/-- Equation (26), with relative error constant one and degree ceiling eight. -/
theorem lemma_8_1 {a β χ δ c₀ W : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hχ : a < χ) (hδ : 0 < δ)
    (hχ₁ : χ < 1/2-(5+δ)*a-β) (hc₀ : 0 < c₀) (hW : 0 ≤ W) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (J : DLP.Complex V),
      N ≤ Fintype.card V →
      let n := J.order
      let E := J.graph.edgeFinset
      let H := J.faces.image triEdges
      let b := (E.card : ℝ)/3
      c₀*n^2 ≤ b → b ≤ n^2 →
      ∀ (x : Face J → ℝ), UnitOpt J x → (∀ T, x T ≤ W/n) →
      let w : Finset (Sym2 V) → ℝ := fun T =>
        if h : ∃ u : Face J, triEdges u.val = T then x (Classical.choose h) else 0
      let t := ⌊b*(1-n^(-a))⌋₊
      let γ := n^(-χ)
      let Y := frozenGreedyRun (n := t) E H w γ (relativeScale b)
      let p := decisionTableLaw (fun _ : Fin t => frozenGreedyKernel w)
      (1/2 : ℝ) ≤ pProb p (fun ω => (Y t ω).running = true ∧
        (∃ d : Fin t → ℝ, (∀ i, |d i| ≤ γ) ∧ ∀ i : Fin t,
          (∑ T ∈ (Y i ω).live, w T) = b*((b-i.val)/b)^3*(1+d i)) ∧
        ∀ v : V, resourceCount (physicalVertexStar v) (Y t ω) ≤ (⌈8*n^(1-a)⌉₊ : ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_gibbs_good_histories ha hβ hχ hδ hχ₁ hc₀ hW
  refine ⟨max N 1,?_⟩
  intro V _ J hn n E H b hb₀ hb₁ x hx hu w t γ Y p
  have hpos : 0 < n := Nat.cast_pos.mpr ((le_max_right N 1).trans hn)
  have hb : 0 < b := (mul_pos hc₀ (by positivity : 0 < n^2)).trans_le hb₀
  have hw (T : Finset (Sym2 V)) : 0 ≤ w T := by
    dsimp only [w]
    split
    · exact (hx.1 _).le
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
  have hwB (T : Finset (Sym2 V)) (hT : T ∈ H) : w T ≤ W/n := by
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    exact (le_of_eq (hwx ⟨U,hU⟩)).trans (hu ⟨U,hU⟩)
  obtain ⟨ht,_,_,_,hg⟩ := hN J ((le_max_left _ _).trans hn) hb₀ hb₁ x w hx.2.1 hw hwB hwx
  have hP : IsPMF p := decisionTable_isPMF _ (fun _ => frozenGreedyKernel_isPMF w hw)
  apply hg.trans (pProb_mono hP ?_)
  rintro ω ⟨hr,hg',hd⟩
  have hT : (t:ℝ) ≤ b := (Nat.cast_le.mpr ht).trans (Nat.floor_le hb.le)
  have h3 := (physical_live_triangle_system J.faces (fun T h => (J.face_valid T h).card_eq)).1
  obtain ⟨d,habs,he⟩ := runningGreedy_quadratic_mass_deviations E H
    (show (E.card : ℝ) = 3*b by unfold b; ring) h3 w γ ω (le_refl t) hT hr
    (fun i => hg' i i.isLt)
  refine ⟨hr,⟨d,habs,?_⟩,hd⟩
  intro i
  rw [he i]
  unfold relativeScale
  field_simp

theorem lemma_9_1 {V : Type} [Fintype V] [Nonempty V] (C : DLP.Complex V)
    (X L : Finset (Sym2 V)) (hXL : Disjoint X L)
    (u v : Sym2 V → V) (hlabel : ∀ e ∈ L, s(u e,v e) = e)
    (D K : ℕ) (hD : 0 < D) (hKD : 32*D ≤ K)
    (hdeg : ∀ a : V, (L.filter (fun f => a ∈ f)).card ≤ D)
    (hcand : ∀ e ∈ L, K ≤ ((C.link (u e) (v e)).filter
       (fun z => reserveSides (u e) (v e) z ⊆ X)).card) :
    ∃ z : (↥L) → V,
      (∀ e, C.Tri (u e.val) (v e.val) (z e) ∧ reserveSides (u e.val) (v e.val) (z e) ⊆ X) ∧
      ∀ f g, f ≠ g → Disjoint (reserveSides (u f.val) (v f.val) (z f))
        (reserveSides (u g.val) (v g.val) (z g)) := by
  let cand := fun e => (C.link (u e) (v e)).filter (fun z => reserveSides (u e) (v e) z ⊆ X)
  obtain ⟨z,hz,hdis⟩ := reserve_cover_lll X L hXL u v hlabel cand D K (by omega) hKD hdeg hcand (by
    intro e _ w hw
    obtain ⟨hl,hs⟩ := mem_filter.mp hw
    have ht := C.tri_ne (C.mem_link.mp hl)
    exact ⟨ht.2.1.symm,ht.2.2.symm,hs⟩)
  exact ⟨z,fun e => ⟨C.mem_link.mp (mem_filter.mp (hz e)).1,(mem_filter.mp (hz e)).2⟩,hdis⟩
end PaperE
end


noncomputable section
open Classical Finset SimpleGraph DLP TypedTriangle DLP.PaperD.Below DLP.R10
open DLP.Round8 DLP.Round11 DLP.Round16 DLP.ComplexIncidence NashWilliams18
open Pseudorandom DLP.Published.Lee PartitionedTriangleAbsorption.BlowupB PartitionedTriangleAbsorption.OnePart
namespace PaperE
set_option maxHeartbeats 4500000

namespace Five
variable {V : Type} [Fintype V]

def cell (p : V → Fin 5) (i : Fin 5) := univ.filter fun v => p v = i

def graph (p : V → Fin 5) : SimpleGraph V where
  Adj u v := p u ≠ p v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

def n (V : Type) [Fintype V] : ℝ := Fintype.card V

structure Parts (p : V → Fin 5) (x : ℝ) : Prop where
  pos : 0 < n V
  x0 : 0 < x
  x1 : x < 1/100
  large : ((cell p 0).card : ℝ) = (1/4+x)*n V
  small : ∀ i, i ≠ 0 → ((cell p i).card : ℝ) = (3/16-x/4)*n V
  mult : ∀ i, 6 ∣ (cell p i).card

def score (a y : Fin 5 → ℝ) (m : ℝ) :=
  (∑ i, y i)*(m-∑ i, y i) - ∑ i, y i*(a i-y i)

/-- Rounding the split of one part changes the cut affinely. -/
lemma score_update (a y : Fin 5 → ℝ) (m : ℝ) (i : Fin 5) (v : ℝ) :
    score a (Function.update y i v) m =
    score a y m + (v-y i)*(m-2*(∑ j, y j)+2*y i-a i) := by
  unfold score
  rw [← add_sum_erase _ (fun j => Function.update y i v j) (mem_univ i),
      ← add_sum_erase _ (fun j => Function.update y i v j * (a j-Function.update y i v j)) (mem_univ i),
      ← add_sum_erase _ y (mem_univ i), ← add_sum_erase _ (fun j => y j*(a j-y j)) (mem_univ i)]
  have h₁ : (∑ j ∈ univ.erase i, Function.update y i v j) = ∑ j ∈ univ.erase i, y j :=
    sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  have h₂ : (∑ j ∈ univ.erase i, Function.update y i v j*(a j-Function.update y i v j)) =
      ∑ j ∈ univ.erase i, y j*(a j-y j) := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h₁,h₂,Function.update_self]
  ring

lemma round_parts (a y : Fin 5 → ℝ) (m : ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ a i)
    (S : Finset (Fin 5)) :
    ∃ z, score a y m ≤ score a z m ∧ (∀ i, 0 ≤ z i ∧ z i ≤ a i) ∧
      ∀ i ∈ S, z i = 0 ∨ z i = a i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨y,le_rfl,hy,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz,hb,hr⟩ := ih
    let L := m-2*(∑ j, z j)+2*z i-a i
    let v := if 0 ≤ L then a i else 0
    have hv : v = 0 ∨ v = a i := by unfold v; split <;> simp
    refine ⟨Function.update z i v,hz.trans ?_,?_,?_⟩
    · rw [score_update,le_add_iff_nonneg_right]
      change 0 ≤ (v-z i)*L
      unfold v
      split
      · exact mul_nonneg (sub_nonneg.mpr (hb i).2) (by assumption)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(hb i).1]) (by linarith)
    · intro j
      by_cases he : j=i
      · subst j
        rw [Function.update_self]
        rcases hv with h|h <;> rw [h] <;> constructor <;> linarith [(hb i).1,(hb i).2]
      rw [Function.update_of_ne he]
      exact hb j
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j; simpa using hv
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ h))]
      exact hr j h

lemma cut_formula (p : V → Fin 5) (S : Finset V) :
    (cutSize (graph p) S : ℝ) = score (fun i => (cell p i).card)
      (fun i => ((cell p i ∩ S).card : ℝ)) (n V) := by
  let a := fun i => ((cell p i).card : ℝ)
  let y := fun i => ((cell p i ∩ S).card : ℝ)
  have hf (x : V) :
      (∑ u, if (graph p).Adj x u ∧ x ∈ S ∧ u ∉ S then (1:ℝ) else 0) =
        if x ∈ S then n V - S.card - (a (p x)-y (p x)) else 0 := by
    by_cases hx : x ∈ S
    · simp only [hx,true_and,ite_true]
      rw [sum_boole]
      have eq : (univ.filter (fun u => (graph p).Adj x u ∧ u ∉ S)) =
          (univ \ S) \ (cell p (p x) \ S) := by
        ext u
        simp only [mem_filter,mem_univ,true_and,mem_sdiff,cell]
        change (p x ≠ p u ∧ u ∉ S) ↔ _
        rw [ne_comm]; tauto
      rw [eq]
      have h₁ := card_sdiff_add_card_eq_card (show cell p (p x) \ S ⊆ univ \ S from
        sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
      have h₂ := card_sdiff_add_card_inter (cell p (p x)) S
      have h₃ := card_sdiff_add_card_eq_card (subset_univ S)
      rw [card_univ] at h₃
      dsimp [a,y,n]
      have h₁' := congrArg (Nat.cast : ℕ → ℝ) h₁
      have h₂' := congrArg (Nat.cast : ℕ → ℝ) h₂
      have h₃' := congrArg (Nat.cast : ℕ → ℝ) h₃
      push_cast at h₁' h₂' h₃'
      linarith
    simp [hx]
  rw [le_antisymm (Sampling.cutSize_le_pairs _ _) (Sampling.pairs_le_cutSize _ _)]
  simp_rw [hf]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have fib (i : Fin 5) : (S.filter (fun v => p v = i)) = cell p i ∩ S := by
    ext v; simp [cell,and_comm]
  have tot : ∑ i, y i = (S.card : ℝ) := by
    have hh := sum_card_fiberwise_eq_card_filter S univ p
    simp [fib] at hh
    dsimp [y]
    rw [← Nat.cast_sum,hh]
  change _ = score a y (n V)
  rw [← sum_fiberwise S p]
  have hsum (i : Fin 5) :
      (∑ x ∈ S.filter (fun v => p v = i), (n V - S.card - (a (p x)-y (p x)))) =
      y i*(n V - S.card - (a i-y i)) := by
    calc
      _ = ∑ _x ∈ S.filter (fun v => p v = i), (n V - S.card - (a i-y i)) :=
        sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,fib]
  simp_rw [hsum]
  unfold score
  simp only [mul_sub,sum_sub_distrib,← sum_mul,tot]



variable {p : V → Fin 5} {x : ℝ}

lemma cut_sharp (hp : Parts p x) :
    let M := (1-4*(1/16-3*x/4)^2)*(n V)^2/4
    (∀ S, (cutSize (graph p) S : ℝ) ≤ M) ∧
    (∃ S, (cutSize (graph p) S : ℝ) = M) ∧ M < 0.99*(n V)^2/4 := by
  intro M
  let a := fun i => ((cell p i).card : ℝ)
  let A := (1/4+x)*n V
  let B := (3/16-x/4)*n V
  have ha : a 0 = A := hp.large
  have hb : ∀ i, i ≠ 0 → a i = B := hp.small
  have hn : n V = A+4*B := by unfold A B; ring
  have hba : B ≤ A := by unfold A B; nlinarith [hp.pos,mul_pos hp.pos hp.x0]
  have hpos : 0 < B := mul_pos (by linarith [hp.x1]) hp.pos
  have hM : M = (A+B)*(3*B) := by unfold M A B; ring
  refine ⟨?_,?_,?_⟩
  · intro S
    let y := fun i => ((cell p i ∩ S).card : ℝ)
    have hy : ∀ i, 0 ≤ y i ∧ y i ≤ a i :=
      fun _ => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (card_le_card inter_subset_left)⟩
    rw [cut_formula]
    obtain ⟨z,hz,_,hr⟩ := round_parts a y (n V) hy univ
    apply hz.trans
    have he : (∑ i, z i * (a i-z i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rcases hr i hi with h|h <;> simp [h]
    let F := (univ.erase (0:Fin 5)).filter fun i => z i = B
    have hF : F.card ≤ 4 := by
      have h := card_le_card (filter_subset (fun i => z i = B) (univ.erase (0:Fin 5)))
      simpa [F] using h
    have hsum : ∑ i, z i = z 0 + F.card*B := by
      rw [← add_sum_erase _ z (mem_univ 0)]
      congr 1
      calc
        _ = ∑ i ∈ univ.erase (0:Fin 5), if z i = B then B else 0 := by
          apply sum_congr rfl
          intro i hi
          rcases hr i (mem_univ i) with h|h
          · simp [h,hpos.ne]
          · rw [h,hb i (mem_erase.mp hi).1,ite_eq_left rfl]
        _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]
    unfold score
    rw [he,sub_zero,hsum,hM,hn]
    have hgap : z 0 + F.card*B ≤ A+B ∨ 3*B ≤ z 0 + F.card*B := by
      rcases hr 0 (mem_univ _) with h|h
      · rw [h,zero_add]
        by_cases h' : F.card ≤ 2
        · left; nlinarith [show (F.card : ℝ) ≤ 2 by exact_mod_cast h']
        · right
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 ≤ F.card by omega)) hpos.le
      · rw [h,ha]
        by_cases h' : F.card ≤ 1
        · left; nlinarith [show (F.card : ℝ) ≤ 1 by exact_mod_cast h']
        · right; nlinarith [show (2:ℝ) ≤ F.card by exact_mod_cast (show 2 ≤ F.card by omega)]
    have hAB : A+B ≤ 3*B := by unfold A B; nlinarith [mul_lt_mul_of_pos_right hp.x1 hp.pos,hp.pos]
    rcases hgap with h|h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (h.trans hAB))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hAB.trans h))]
  · let S := cell p 0 ∪ cell p 1
    refine ⟨S,?_⟩
    have h0 : cell p 0 ∩ S = cell p 0 := inter_eq_left.mpr subset_union_left
    have h1 : cell p 1 ∩ S = cell p 1 := inter_eq_left.mpr subset_union_right
    have hrest (i : Fin 5) (hi : i ≠ 0) (hi' : i ≠ 1) : cell p i ∩ S = ∅ := by
      ext v
      simp [cell,S]
      grind
    rw [cut_formula]
    unfold score
    simp only [Fin.sum_univ_succ,Fintype.sum_empty,add_zero]
    have h2 := hrest 2 (by decide) (by decide)
    have h3 := hrest 3 (by decide) (by decide)
    have h4 := hrest 4 (by decide) (by decide)
    norm_num [h0,h1,h2,h3,h4,hp.large,hp.small 1 (by decide),M]
    ring
  · unfold M
    have hl : 1-4*(1/16-3*x/4)^2 < 0.99 := by nlinarith [hp.x1,sq_nonneg (x-1/100)]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hl (sq_pos_of_pos hp.pos)) (by norm_num)



lemma Parts.total (hp : Parts p x) : 6 ∣ Fintype.card V := by
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset V) univ p
  simp at h
  rw [← h]
  exact dvd_sum fun i _ => hp.mult i

lemma Parts.small_pos (hp : Parts p x) : 0 < (3/16-x/4)*n V :=
  mul_pos (by linarith [hp.x1]) hp.pos

lemma Parts.compare (hp : Parts p x) : (3/16-x/4)*n V ≤ (1/4+x)*n V :=
  mul_le_mul_of_nonneg_right (by linarith [hp.x0]) hp.pos.le

lemma Parts.witness (hp : Parts p x) (i : Fin 5) : ∃ v, p v = i := by
  have h : 0 < ((cell p i).card : ℝ) := by
    by_cases hi : i = 0
    · rw [hi,hp.large]; exact hp.small_pos.trans_le hp.compare
    rw [hp.small i hi]; exact hp.small_pos
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp h)
  exact ⟨v,(mem_filter.mp hv).2⟩

lemma div_of_six (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ v, 6 ∣ G.degree v) : DLP.PaperD.Div3 G.edgeFinset := by
  constructor
  · have he : 6 ∣ 2*G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      exact dvd_sum fun i _ => h i
    omega
  · intro v
    rw [← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]
    have := h v
    omega

def complete (G : SimpleGraph V) [DecidableRel G.Adj] : DLP.Complex V :=
  ⟨G,G.cliqueFinset 3,fun _ h => mem_cliqueFinset_iff.mp h⟩

lemma complete_link (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    (complete G).link u v = (complete G).common u v := by
  ext w
  rw [DLP.Complex.mem_link,DLP.Complex.mem_common]
  change {u,v,w} ∈ G.cliqueFinset 3 ↔ G.Adj u w ∧ G.Adj v w
  simp only [mem_cliqueFinset_iff,is3Clique_triple_iff,h,true_and]

lemma deg_real (C : DLP.Complex V) (v : V) :
    C.degree v = (C.graph.degree v : ℝ) := by
  have e : C.nbrs v = C.graph.neighborFinset v := by ext; simp
  rw [DLP.Complex.degree,e,card_neighborFinset_eq_degree]

lemma full_degree (C : DLP.Complex V) (hc : C.graph = graph p) (v : V) :
    C.degree v + (cell p (p v)).card = n V := by
  have e : C.nbrs v = univ \ cell p (p v) := by
    ext u; simp [hc,cell,graph]; exact ne_comm
  rw [DLP.Complex.degree,e]
  unfold n
  exact_mod_cast (by simpa using card_sdiff_add_card_eq_card (subset_univ (cell p (p v))) :
    (univ \ cell p (p v)).card + (cell p (p v)).card = Fintype.card V)

lemma six_degree (hp : Parts p x) (v : V) : 6 ∣ (graph p).degree v := by
  have h := full_degree (complete (graph p)) rfl v
  rw [deg_real] at h
  have h' : (graph p).degree v + (cell p (p v)).card = Fintype.card V := by
    change (↑((graph p).degree v) : ℝ) + _ = (Fintype.card V : ℝ) at h
    exact_mod_cast h
  have := hp.mult (p v)
  have := hp.total
  omega

lemma degree_bounds (hp : Parts p x) (C : DLP.Complex V) (hc : C.graph = graph p) (v : V) :
    (3/4-x)*n V ≤ C.degree v ∧ C.degree v ≤ (13/16+x/4)*n V := by
  have h := full_degree C hc v
  by_cases e : p v = 0
  · rw [e,hp.large] at h
    constructor <;> linarith [hp.compare]
  rw [hp.small _ e] at h
  constructor <;> linarith [hp.compare]

lemma common_bound (hp : Parts p x) (C : DLP.Complex V) (hc : C.graph = graph p)
    (v w : V) (h : C.graph.Adj v w) :
    (9/16-3*x/4)*n V ≤ ((C.common v w).card : ℝ) := by
  rw [hc] at h
  change p v ≠ p w at h
  have eq : C.common v w = univ \ (cell p (p v) ∪ cell p (p w)) := by
    ext a; simp [hc,graph,cell,not_or]; grind
  have dis : Disjoint (cell p (p v)) (cell p (p w)) := by
    simp [Finset.disjoint_left,cell]; grind
  have e := card_sdiff_add_card_eq_card (subset_univ (cell p (p v) ∪ cell p (p w)))
  rw [← eq,card_union_of_disjoint dis,card_univ] at e
  have H := congrArg (Nat.cast : ℕ → ℝ) e
  push_cast at H
  change _ + _ = n V at H
  by_cases hv : p v = 0
  · rw [hv,hp.large,hp.small _ (by grind)] at H; linarith
  rw [hp.small _ hv] at H
  by_cases hw : p w = 0
  · rw [hw,hp.large] at H; linarith
  rw [hp.small _ hw] at H
  linarith [hp.compare]

def marked (p : V → Fin 5) (M : Finset V) : DLP.Complex V where
  graph := graph p
  faces := ((graph p).cliqueFinset 3).filter fun T => ¬T ⊆ M
  face_valid _ ht := mem_cliqueFinset_iff.mp (mem_filter.mp ht).1

def Marking (p : V → Fin 5) (M : Finset V) (k : ℕ) : Prop :=
  ∃ I : Finset (Fin 5), I.card = 3 ∧
    (∀ v ∈ M, p v ∈ I) ∧ ∀ i ∈ I, (cell p i ∩ M).card = k

lemma mark_exists (hp : Parts p x) {η : ℝ} (he : η ≤ 1/100)
    (I : Finset (Fin 5)) (_hi : I.card = 3) :
    ∃ M : Finset V, (∀ v ∈ M, p v ∈ I) ∧ ∀ i ∈ I, (cell p i ∩ M).card = ⌊η*n V/2⌋₊ := by
  let k := ⌊η*n V/2⌋₊
  have hsmall : η*n V/2 ≤ (3/16-x/4)*n V := by
    nlinarith [mul_le_mul_of_nonneg_right he hp.pos.le,mul_lt_mul_of_pos_right hp.x1 hp.pos,hp.pos]
  have h (i : Fin 5) : ∃ S ⊆ cell p i, S.card = k := by
    apply exists_subset_card_eq
    apply Nat.floor_le_of_le
    by_cases e : i=0
    · rw [e,hp.large]; exact hsmall.trans hp.compare
    rw [hp.small _ e]; exact hsmall
  choose S hs hk using h
  refine ⟨I.biUnion S,?_,?_⟩
  · intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    rw [(mem_filter.mp (hs i hv)).2]; exact hi
  · intro i hi
    have eq : cell p i ∩ I.biUnion S = S i := by
      ext v
      constructor
      · intro hv
        obtain ⟨hc,hu⟩ := mem_inter.mp hv
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp hu
        rwa [← (mem_filter.mp hc).2, (mem_filter.mp (hs j hj)).2]
      intro hv; exact mem_inter.mpr ⟨hs i hv,mem_biUnion.mpr ⟨i,hi,hv⟩⟩
    rw [eq]; exact hk i

lemma marked_bound {M : Finset V} {k : ℕ} (hm : Marking p M k) {u v : V}
    (huv : (marked p M).graph.Adj u v) : ((marked p M).missing u v).card ≤ k := by
  obtain ⟨I,hI,hM,hcard⟩ := hm
  let C := marked p M
  have hh (w : V) (hw : w ∈ C.missing u v) :
      u ∈ M ∧ v ∈ M ∧ w ∈ M ∧ p u ≠ p w ∧ p v ≠ p w := by
    obtain ⟨hc,hl⟩ := mem_sdiff.mp hw
    obtain ⟨h₁,h₂⟩ := C.mem_common.mp hc
    have ht : {u,v,w} ⊆ M := by
      by_contra hn
      apply hl
      exact C.mem_link.mpr (mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr
        (is3Clique_triple_iff.mpr ⟨huv,h₁,h₂⟩),hn⟩)
    exact ⟨ht (by simp),ht (by simp),ht (by simp),h₁,h₂⟩
  by_cases hne : (C.missing u v).Nonempty
  · obtain ⟨w,hw⟩ := hne
    obtain ⟨hu,hv,hwM,huw,hvw⟩ := hh w hw
    change p u ≠ p v at huv
    have he : ({p u,p v,p w} : Finset (Fin 5)) = I :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff,hM _ hu,hM _ hv,hM _ hwM])
        (by rw [hI,card_eq_three.mpr ⟨p u,p v,p w,huv,huw,hvw,rfl⟩])
    rw [← hcard _ (hM _ hwM)]
    apply card_le_card
    intro z hz
    obtain ⟨_,_,hzM,huz,hvz⟩ := hh z hz
    have hzI := hM _ hzM
    rw [← he] at hzI
    simp only [mem_insert,mem_singleton] at hzI
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by grind⟩,hzM⟩
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp



/-- Select arbitrary blocks in two smaller parts. -/
structure Blocks (p : V → Fin 5) (B C : Finset V) (k : ℕ) : Prop where
  left : B ⊆ cell p 1
  right : C ⊆ cell p 2
  b : B.card = k
  c : C.card = k
  scale : 16*k = Fintype.card V
  six : 6 ∣ k

def deleted (p : V → Fin 5) (B C : Finset V) : SimpleGraph V where
  Adj u v := p u ≠ p v ∧ ¬(u ∈ B ∧ v ∈ C) ∧ ¬(u ∈ C ∧ v ∈ B)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,fun a => h.2.2 a.symm,fun a => h.2.1 a.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {B C : Finset V} {k : ℕ}

lemma Blocks.one (b : Blocks p B C k) {v} (hv : v ∈ B) : p v = 1 := (mem_filter.mp (b.left hv)).2
lemma Blocks.two (b : Blocks p B C k) {v} (hv : v ∈ C) : p v = 2 := (mem_filter.mp (b.right hv)).2
lemma Blocks.ratio (b : Blocks p B C k) : (k : ℝ) = n V/16 := by
  unfold n; rw [← b.scale]; push_cast; ring

lemma blocks_exist (hp : Parts p x) (hk : 16*k = Fintype.card V) (hs : 6 ∣ k) :
    ∃ B C, Blocks p B C k := by
  have h : (k : ℝ) = n V/16 := by unfold n; rw [← hk]; push_cast; ring
  have he (i : Fin 5) (hi : i ≠ 0) : k ≤ (cell p i).card := by
    refine (show (k:ℝ) ≤ ((cell p i).card : ℝ) → _ from Nat.cast_le.mp) ?_
    rw [hp.small i hi,h]
    nlinarith [mul_lt_mul_of_pos_right hp.x1 hp.pos,hp.pos]
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (he 1 (by decide))
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq (he 2 (by decide))
  exact ⟨B,C,hB,hC,hb,hc,hk,hs⟩

lemma degree_loss (b : Blocks p B C k) (v : V) :
    (deleted p B C).degree v + (if v ∈ B ∪ C then k else 0) = (graph p).degree v := by
  let D := if v ∈ B then C else if v ∈ C then B else ∅
  have eq : D.card = if v ∈ B ∪ C then k else 0 := by
    by_cases hv : v ∈ B
    · simp [D,hv,b.c]
    by_cases hu : v ∈ C <;> simp [D,hv,hu,b.b]
  have sub : D ⊆ (graph p).neighborFinset v := by
    intro w hw
    rw [mem_neighborFinset]
    change p v ≠ p w
    dsimp [D] at hw
    split at hw
    · rw [b.one (by assumption),b.two hw]; decide
    split at hw
    · rw [b.two (by assumption),b.one hw]; decide
    simp at hw
  have h : (deleted p B C).neighborFinset v = (graph p).neighborFinset v \ D := by
    ext w
    rw [mem_sdiff,mem_neighborFinset,mem_neighborFinset]
    change (p v ≠ p w ∧ ¬(v ∈ B ∧ w ∈ C) ∧ ¬(v ∈ C ∧ w ∈ B)) ↔ p v ≠ p w ∧ w ∉ D
    by_cases hv : v ∈ B
    · have hu : v ∉ C := fun e => by have hh := (b.one hv).symm.trans (b.two e); contradiction
      simp [D,hv,hu]
    by_cases hu : v ∈ C <;> simp [D,hv,hu]
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree (graph p),h,← eq]
  exact card_sdiff_add_card_eq_card sub

lemma edges_deleted (b : Blocks p B C k) :
    (deleted p B C).edgeFinset.card + k^2 = (graph p).edgeFinset.card := by
  have h := sum_congr (s₁ := univ) rfl (fun v _ => degree_loss b v)
  have hd : Disjoint B C := Finset.disjoint_left.mpr fun v hv hv' => by
    have := (b.one hv).symm.trans (b.two hv')
    contradiction
  rw [sum_add_distrib,sum_degrees_eq_twice_card_edges,sum_degrees_eq_twice_card_edges,
      ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,card_union_of_disjoint hd,
      b.b,b.c] at h
  nlinarith

lemma deleted_common (hp : Parts p x) (b : Blocks p B C k) {u v : V} (hu : p u = 0) (hv : v ∈ B) :
    let J := complete (deleted p B C)
    J.graph.Adj u v ∧ ((J.link u v).card : ℝ) = (1/2-3*x/4)*n V := by
  intro J
  have hu₁ : u ∉ B := fun e => by have := hu.symm.trans (b.one e); contradiction
  have hu₂ : u ∉ C := fun e => by have := hu.symm.trans (b.two e); contradiction
  have he : (deleted p B C).Adj u v := by
    change p u ≠ p v ∧ _
    exact ⟨by rw [hu,b.one hv]; decide,fun h => hu₁ h.1,fun h => hu₂ h.1⟩
  refine ⟨he,?_⟩
  have h₀ : cell p 0 ⊆ J.nbrs v := by
    intro w hw
    have hw' := (mem_filter.mp hw).2
    have hw₁ : w ∉ B := fun e => by have := hw'.symm.trans (b.one e); contradiction
    have hw₂ : w ∉ C := fun e => by have := hw'.symm.trans (b.two e); contradiction
    apply J.mem_nbrs.mpr
    exact ⟨by rw [b.one hv,hw']; decide,fun h => hw₂ h.2,fun h => hw₁ h.2⟩
  have hn : J.common u v = J.nbrs v \ cell p 0 := by
    ext w
    rw [DLP.Complex.mem_common,mem_sdiff,DLP.Complex.mem_nbrs]
    change ((deleted p B C).Adj u w ∧ _) ↔ _
    simp [deleted,hu,hu₁,hu₂,cell]
    grind
  have H := card_sdiff_add_card_eq_card h₀
  rw [← hn] at H
  have H' := congrArg (Nat.cast : ℕ → ℝ) H
  push_cast at H'
  rw [hp.large] at H'
  change _ + _ = J.degree v at H'
  rw [deg_real] at H'
  have hd := degree_loss b v
  rw [ite_eq_left (mem_union_left C hv)] at hd
  have hd' := congrArg (Nat.cast : ℕ → ℝ) hd
  push_cast at hd'
  have hi := full_degree (complete (graph p)) rfl v
  rw [deg_real,hp.small _ (by rw [b.one hv]; decide)] at hi
  rw [show J.link u v = J.common u v from complete_link _ he]
  change _ + _ = (↑((deleted p B C).degree v) : ℝ) at H'
  change (↑((graph p).degree v) : ℝ) + _ = _ at hi
  linarith only [H',hi,hd',b.ratio]



lemma deleted_degree (hp : Parts p x) (b : Blocks p B C k) (v : V) :
    let J := complete (deleted p B C)
    (3/4-x)*n V ≤ J.degree v ∧
    (v ∈ B ∪ C → J.degree v = (3/4+x/4)*n V) ∧
    (p v = 0 → J.degree v = (3/4-x)*n V) := by
  intro J
  have h := full_degree (complete (graph p)) rfl v
  rw [deg_real] at h
  change (↑((graph p).degree v) : ℝ) + _ = _ at h
  rw [deg_real]
  have hd := degree_loss b v
  change (3/4-x)*n V ≤ ((deleted p B C).degree v : ℝ) ∧
    (v ∈ B ∪ C → (↑((deleted p B C).degree v) : ℝ) = _) ∧
    (p v = 0 → (↑((deleted p B C).degree v) : ℝ) = _)
  by_cases hv : v ∈ B ∪ C
  · have ne : p v ≠ 0 := by
      rcases mem_union.mp hv with h|h
      · rw [b.one h]; decide
      rw [b.two h]; decide
    rw [hp.small _ ne] at h
    rw [ite_eq_left hv] at hd
    have hd' := congrArg (Nat.cast : ℕ → ℝ) hd
    push_cast at hd'
    exact ⟨by linarith [b.ratio,mul_pos hp.x0 hp.pos],fun _ => by linarith [b.ratio],
      fun e => (ne e).elim⟩
  simp only [hv,ite_false,add_zero] at hd
  rw [hd]
  have hh := (degree_bounds hp (complete (graph p)) rfl v).1
  rw [deg_real] at hh
  exact ⟨hh,fun e => (hv e).elim,fun e => by rw [e,hp.large] at h; linarith⟩

end Five

open Five

/-- Section 1. The marked family and the stronger local estimate for *any*
face family obeying the same per-edge allowance. -/
theorem five_parts {V : Type} [Fintype V] (p : V → Fin 5) {x ρ ξ η : ℝ}
    (hp : Parts p x) (hx : x < ξ) (hr : ρ ≤ 1/100) (he : 0 ≤ η) (he' : η ≤ 1/100) :
    let G := Five.graph p
    let m := Five.n V
    let M := (1-4*(1/16-3*x/4)^2)*m^2/4
    DLP.PaperD.Div3 G.edgeFinset ∧
    ((∀ S, (cutSize G S : ℝ) ≤ M) ∧ (∃ S, (cutSize G S : ℝ) = M) ∧ M < 0.99*m^2/4) ∧
    (∀ I : Finset (Fin 5), I.card = 3 → ∃ Z : Finset V,
      (∀ v ∈ Z, p v ∈ I) ∧ (∀ i ∈ I, (cell p i ∩ Z).card = ⌊η*m/2⌋₊) ∧
      (∀ u v, G.Adj u v → ((marked p Z).missing u v).card ≤ ⌊η*m/2⌋₊) ∧
      Conditions (marked p Z) ρ ξ η) ∧
    ∀ C : DLP.Complex V, C.graph = G →
      (∀ u v, G.Adj u v → ((C.missing u v).card : ℝ) ≤ η*m) →
      Conditions C ρ ξ η ∧
      (∀ v, (3/4-x)*m ≤ C.degree v ∧ C.degree v ≤ (13/16+x/4)*m) ∧
      (∃ u v, C.degree u = (3/4-x)*m ∧ C.degree v = (13/16+x/4)*m) ∧
      (∀ d₁ d₂ : ℝ, C.Dense d₁ d₂ → 0 ≤ d₂ → 1-4*d₁-3*d₂ ≤ -4*x) ∧
      ∀ u v, G.Adj u v →
        (9/16-3*x/4)*m ≤ ((C.common u v).card : ℝ) ∧
        0 < (1/16-11*x/4-3*η)*m ∧
        (1/16-11*x/4-3*η)*m ≤ 3*((C.link u v).card : ℝ)-2*max (C.degree u) (C.degree v) := by
  intro G m M
  have hs := cut_sharp hp
  have hm : 0 < m := hp.pos
  have cond (C : DLP.Complex V) (hc : C.graph = G)
      (hf : ∀ u v, G.Adj u v → ((C.missing u v).card : ℝ) ≤ η*m) : Conditions C ρ ξ η := by
    constructor
    · intro v
      exact (mul_le_mul_of_nonneg_right (by linarith : 3/4-ξ ≤ 3/4-x) hm.le).trans (degree_bounds hp C hc v).1
    constructor
    · intro S
      have sub : C.graph ≤ G := le_of_eq hc
      have le : cutSize C.graph S ≤ cutSize G S := by
        apply card_le_card
        intro e he
        obtain ⟨hE,hE'⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_edgeFinset.mpr (edgeSet_mono sub (mem_edgeFinset.mp hE)),hE'⟩
      exact ((Nat.cast_le.mpr le).trans (hs.1 S)).trans (hs.2.2.le.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : (0.99:ℝ) ≤ 1-ρ)
          (sq_nonneg m)) (by norm_num)))
    intro u v huv
    exact hf u v (hc ▸ huv)
  refine ⟨div_of_six _ (six_degree hp),hs,?_,?_⟩
  · intro I hi
    obtain ⟨Z,hz,hk⟩ := mark_exists hp he' I hi
    have hZ : Marking p Z ⌊η*m/2⌋₊ := ⟨I,hi,hz,hk⟩
    refine ⟨Z,hz,hk,fun _ _ ha => marked_bound hZ ha,cond _ rfl ?_⟩
    intro u v huv
    exact (Nat.cast_le.mpr (marked_bound hZ huv)).trans
      ((Nat.floor_le (by positivity : 0 ≤ η*m/2)).trans (by linarith [mul_nonneg he hm.le]))
  intro C hc hf
  obtain ⟨a,ha⟩ := hp.witness 0
  obtain ⟨b,hb⟩ := hp.witness 1
  have hu := full_degree C hc a
  have hv := full_degree C hc b
  rw [ha,hp.large] at hu
  rw [hb,hp.small _ (by decide)] at hv
  have ha' : C.degree a = (3/4-x)*m := by unfold m; linarith
  refine ⟨cond C hc hf,degree_bounds hp C hc,⟨a,b,ha',by unfold m; linarith⟩,?_,?_⟩
  · intro d₁ d₂ hd hd₂
    have hd' : (1-d₁)*m ≤ (3/4-x)*m := (hd.degree a).trans ha'.le
    linarith [(mul_le_mul_iff_left₀ hm).mp hd']
  intro u v ha
  have hcom := common_bound hp C hc u v (by rw [hc]; exact ha)
  have hsum := congrArg (Nat.cast : ℕ → ℝ) (C.missing_card_add_link u v)
  push_cast at hsum
  have hb' := max_le (degree_bounds hp C hc u).2 (degree_bounds hp C hc v).2
  refine ⟨hcom,mul_pos (by linarith [hp.x1]) hm,?_⟩
  dsimp only [m] at hf ⊢
  linarith only [hcom,hsum,hb',hf u v ha]

/-- Section 1.1. All surviving triangles are permitted. -/
theorem five_parts_deleted {V : Type} [Fintype V] (p : V → Fin 5) {x ρ ξ : ℝ}
    (hp : Parts p x) (hx : x < ξ) (hr : ρ ≤ 1/100) {k : ℕ}
    (hk : 16*k = Fintype.card V) (hs : 6 ∣ k) :
    (∃ B C, Blocks p B C k) ∧ ∀ B C, Blocks p B C k →
    let J := complete (deleted p B C)
    let m := Five.n V
    DLP.PaperD.Div3 J.graph.edgeFinset ∧ Conditions J ρ ξ 0 ∧
    J.graph.edgeFinset.card + k^2 = (Five.graph p).edgeFinset.card ∧
    (∀ S, cutSize J.graph S ≤ cutSize (Five.graph p) S) ∧
    (∀ v, (3/4-x)*m ≤ J.degree v ∧ (v ∈ B ∪ C → J.degree v = (3/4+x/4)*m)) ∧
    (∃ u v, p u = 0 ∧ v ∈ B) ∧
    ∀ u v, p u = 0 → v ∈ B → J.graph.Adj u v ∧ J.degree u = (3/4-x)*m ∧
      ((J.link u v).card : ℝ) = (1/2-3*x/4)*m ∧
      3*((J.link u v).card : ℝ)-2*J.degree v = -11*x*m/4 ∧ -11*x*m/4 < 0 := by
  refine ⟨blocks_exist hp hk hs,?_⟩
  intro B C b J m
  have hm : 0 < m := hp.pos
  have hcut (S : Finset V) : cutSize J.graph S ≤ cutSize (Five.graph p) S := by
    apply card_le_card
    intro e he
    obtain ⟨he,hx⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr (edgeSet_mono
      (show J.graph ≤ Five.graph p from fun _ _ h => h.1) (mem_edgeFinset.mp he)),hx⟩
  refine ⟨div_of_six _ ?_,⟨?_,?_,?_⟩,edges_deleted b,hcut,
    fun v => ⟨(deleted_degree hp b v).1,(deleted_degree hp b v).2.1⟩,?_,?_⟩
  · intro v
    change 6 ∣ (deleted p B C).degree v
    have hl := degree_loss b v
    have := six_degree hp v
    split at hl <;> omega
  · intro v
    exact (mul_le_mul_of_nonneg_right (by linarith : 3/4-ξ ≤ 3/4-x) hm.le).trans (deleted_degree hp b v).1
  · intro S
    have H := cut_sharp hp
    exact ((Nat.cast_le.mpr (hcut S)).trans (H.1 S)).trans (H.2.2.le.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith : (0.99:ℝ) ≤ 1-ρ)
        (sq_nonneg m)) (by norm_num)))
  · intro u v ha
    have e : J.link u v = J.common u v := complete_link (deleted p B C) ha
    simp [DLP.Complex.missing,e]
  · obtain ⟨u,hu⟩ := hp.witness 0
    have hv : 0 < B.card := by rw [b.b]; exact Nat.cast_pos.mp (b.ratio.symm ▸ (div_pos hm (by norm_num : (0:ℝ)<16)))
    obtain ⟨v,hv⟩ := card_pos.mp hv
    exact ⟨u,v,hu,hv⟩
  intro u v hu hv
  obtain ⟨he,hl⟩ := deleted_common hp b hu hv
  have hd : J.degree v = (3/4+x/4)*m := (deleted_degree hp b v).2.1 (mem_union_left _ hv)
  refine ⟨he,(deleted_degree hp b u).2.2 hu,hl,?_,by nlinarith [mul_pos hp.x0 hm]⟩
  change ((J.link u v).card : ℝ) = (1/2-3*x/4)*m at hl
  rw [hl,hd]; ring
end PaperE
end

noncomputable section
open Classical Finset SimpleGraph DLP TypedTriangle DLP.PaperD.Below DLP.R10
open DLP.Round8 DLP.Round11 DLP.Round16 DLP.ComplexIncidence NashWilliams18
open Pseudorandom DLP.Published.Lee PartitionedTriangleAbsorption.BlowupB PartitionedTriangleAbsorption.OnePart
namespace PaperE
set_option maxHeartbeats 600000

open Five

/-- Arbitrarily large common orders for both examples, for every rational x. -/
theorem five_parts_orders (x : ℚ) (h₀ : 0 < (x : ℝ)) (h₁ : (x : ℝ) < 1/100) (N : ℕ) :
    ∃ m k : ℕ, N ≤ m ∧ 16*k = m ∧ 6 ∣ k ∧ ∃ p : Fin m → Fin 5, Parts p x := by
  let d := x.den
  let u := x.num.toNat
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr x.den_pos
  have hx : (x : ℝ)*d = (x.num : ℝ) := by
    rw [Rat.cast_def]
    exact div_mul_cancel₀ _ hd.ne'
  have hn : 0 < (x.num : ℝ) := hx ▸ mul_pos h₀ hd
  have hu : (x : ℝ)*d = (u : ℝ) := by
    have hnn : (0:ℤ) ≤ x.num := by exact_mod_cast hn.le
    rw [hx]
    exact_mod_cast (Int.toNat_of_nonneg hnn).symm
  have hlt : 4*u ≤ 3*d := by
    have h : 4*(u:ℝ) ≤ 3*(d:ℝ) := by nlinarith [mul_lt_mul_of_pos_right h₁ hd]
    exact_mod_cast h
  let r := 6*(N+1)
  let A := (4*d+16*u)*r
  let B := (3*d-4*u)*r
  let k := d*r
  let m := 16*k
  let s := fun i : Fin 5 => if i=0 then A else B
  have he : Fintype.card (Σ i, Fin (s i)) = m := by
    rw [Fintype.card_sigma]
    norm_num [s,Fin.sum_univ_succ]
    unfold A B m k
    rw [Nat.sub_mul]
    have hs := Nat.mul_le_mul_right r hlt
    simp only [add_mul,mul_assoc] at hs ⊢
    omega
  have hm : N ≤ m := by
    have h : 1 ≤ d := x.den_pos
    have hh := Nat.mul_le_mul_right r h
    simp only [one_mul] at hh
    unfold m k
    dsimp [r] at hh ⊢
    omega
  let e : Fin m ≃ (Σ i, Fin (s i)) := Fintype.equivOfCardEq (by rw [he,Fintype.card_fin])
  let p : Fin m → Fin 5 := fun v => (e v).1
  have hc (i : Fin 5) : (cell p i).card = s i := by
    let f : Fin (s i) → Fin m := fun j => e.symm ⟨i,j⟩
    have eq : cell p i = univ.image f := by
      ext v
      obtain ⟨⟨a,j⟩,rfl⟩ := e.symm.surjective v
      rw [cell,mem_filter,mem_image]
      simp only [p,Equiv.apply_symm_apply,mem_univ,true_and]
      constructor
      · intro h
        subst a
        exact ⟨j,rfl⟩
      · rintro ⟨k,hk⟩
        exact (congrArg Sigma.fst (e.symm.injective hk)).symm
    rw [eq,card_image_of_injective _ (show Function.Injective f from fun _ _ h =>
      (Sigma.mk.inj (e.symm.injective h)).2 |> eq_of_heq),card_univ,Fintype.card_fin]
  have hr : 6 ∣ r := dvd_mul_right _ _
  have hreal : Five.n (Fin m) = 16*(d:ℝ)*r := by
    unfold Five.n
    rw [Fintype.card_fin]
    simp [m,k,mul_assoc]
  refine ⟨m,k,hm,rfl,dvd_mul_of_dvd_right hr _,p,?_,h₀,h₁,?_,?_,?_⟩
  · rw [hreal]; unfold r; positivity
  · rw [hc,hreal]
    simp only [s,ite_true,A]
    push_cast
    rw [← hu]; ring
  · intro i hi
    rw [hc,hreal]
    simp only [s,hi,ite_false,B,Nat.cast_mul,Nat.cast_sub hlt]
    push_cast
    rw [← hu]; ring
  intro i
  rw [hc]
  unfold s
  split <;> exact dvd_mul_of_dvd_right hr _

/-- The same entropy estimate specializes to the two divisible hosts. -/
def CountEstimate {V : Type} [Fintype V] (C : DLP.Complex V) (s K : ℝ) :=
  ∃ x : Face C → ℝ, UnitOpt C x ∧ (exactDesigns C).Nonempty ∧
    |Real.log (exactDesigns C).card -
      ((∑ T, Real.negMulLog (x T))-(2/3:ℝ)*C.graph.edgeFinset.card)| ≤ K*C.order^(2-s)

theorem example_hosts {V : Type} [Fintype V] (p : V → Fin 5) {x ρ ξ η : ℝ}
    (hp : Parts p x) (hx : x < ξ) (hr : ρ ≤ 1/100) (he : 0 < η) (he' : η ≤ 1/100) :
    (∀ Z, Marking p Z ⌊η*Five.n V/2⌋₊ → Conditions (marked p Z) ρ ξ η ∧
      DLP.PaperD.Div3 (marked p Z).graph.edgeFinset) ∧
    ∀ k B C, Blocks p B C k → Conditions (complete (deleted p B C)) ρ ξ 0 ∧
      DLP.PaperD.Div3 (complete (deleted p B C)).graph.edgeFinset := by
  constructor
  · intro Z hz
    obtain ⟨hd,_,_,hg⟩ := five_parts p hp hx hr he.le he'
    have hmiss : ∀ u v, (Five.graph p).Adj u v →
        (((marked p Z).missing u v).card : ℝ) ≤ η*Five.n V := by
      intro u v huv
      have hn := hp.pos
      exact (Nat.cast_le.mpr (marked_bound hz huv)).trans
        ((Nat.floor_le (by positivity : 0 ≤ η*Five.n V/2)).trans (half_le_self (mul_pos he hn).le))
    exact ⟨(hg (marked p Z) rfl hmiss).1,hd⟩
  intro k B C b
  obtain ⟨hd,hc,_⟩ := (five_parts_deleted p hp hx hr b.scale b.six).2 B C b
  exact ⟨hc,hd⟩

theorem five_parts_count :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
    ∃ ξ η : ℝ, 0 < ξ ∧ 0 < η ∧ η ≤ 1/100 ∧ ∀ s : ℝ, 0 < s → s < 1/24 →
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (m : ℕ) (p : Fin m → Fin 5) (x : ℝ),
      N ≤ m → Parts p x → x < ξ →
      (∀ Z, Marking p Z ⌊η*Five.n (Fin m)/2⌋₊ → CountEstimate (marked p Z) s K) ∧
      ∀ k B C, Blocks p B C k → CountEstimate (complete (deleted p B C)) s K := by
  obtain ⟨r,hr,H⟩ := theorem_1_1
  refine ⟨min r (1/100),lt_min hr (by norm_num),?_⟩
  intro ρ hρ hρ'
  have hρ₁ := hρ'.trans (min_le_right _ _)
  obtain ⟨ξ,h,U,hξ,hh,_,G⟩ := H ρ hρ (hρ'.trans (min_le_left _ _))
  let η := min h (1/100)
  have he : 0 < η := lt_min hh (by norm_num)
  have he' : η ≤ 1/100 := min_le_right _ _
  refine ⟨ξ,η,hξ,he,he',?_⟩
  intro s hs hs'
  obtain ⟨K,hK,N,hN⟩ := G s hs hs'
  refine ⟨K,hK,N,?_⟩
  intro m p x hm hp hx
  have apply_count (C : DLP.Complex (Fin m)) (t : ℝ) (ht : t ≤ h) (hc : Conditions C ρ ξ t)
      (hd : DLP.PaperD.Div3 C.graph.edgeFinset) : CountEstimate C s K := by
    have heq : edges (TypedEncoding.host C) = C.graph.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u v => simp only [TypedTriangle.edges,mem_filter,mem_univ,true_and,mem_edgeFinset,mem_edgeSet]; rfl
    have dc : instDecidableEqFin m = (fun a b : Fin m => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
    obtain ⟨a,b,c⟩ := hc
    have cc : cutBound C ρ := by rw [dc]; exact b
    have hmiss : ∀ u v, C.graph.Adj u v → ((C.missing u v).card : ℝ) ≤ h*C.order := by
      rw [dc]
      exact fun u v huv => (c u v huv).trans (mul_le_mul_of_nonneg_right ht C.order_nonneg)
    obtain ⟨w,hw,hl,ho,_,hd'⟩ := hN m C hm a cc hmiss
    have hdiv : DLP.PaperD.Div3 (edges (TypedEncoding.host C)) := by rw [heq]; exact hd
    have hd2 := hd' hdiv
    rw [dc] at hl ho
    exact ⟨w,⟨hw,hl,ho⟩,hd2⟩
  obtain ⟨hmk,hdel⟩ := example_hosts p hp hx hρ₁ he he'
  exact ⟨fun Z hZ => apply_count (marked p Z) η (min_le_left _ _) (hmk Z hZ).1 (hmk Z hZ).2,
    fun k B C b => apply_count (complete (deleted p B C)) 0 hh.le (hdel k B C b).1 (hdel k B C b).2⟩

end PaperE
end
#print axioms PaperE.proposition_1_2
#print axioms PaperE.lemma_2_1
#print axioms PaperE.lemma_3_1
#print axioms PaperE.lemma_3_2
#print axioms PaperE.lemma_4_1
#print axioms PaperE.proposition_5_1
#print axioms PaperE.lemma_5_2
#print axioms PaperE.lemma_5_3
#print axioms PaperE.corollary_5_4
#print axioms PaperE.lemma_8_1
#print axioms PaperE.lemma_9_1
#print axioms PaperE.five_parts
#print axioms PaperE.five_parts_deleted
#print axioms PaperE.five_parts_orders
#print axioms PaperE.five_parts_count

noncomputable section
open Classical Finset SimpleGraph DLP TypedTriangle DLP.PaperD.Below
namespace PaperE

/-- The two ways of counting the edges of a piece. -/
theorem piece_edge_count {m p k r : ℕ} (h : Rooted.EdgeCount m p k r) :
    m = 15*k + 39*r ∧ m ≤ 54*k ∧ 2*m + 13*p = 69*k ∧ m = 5*p + 69*r := by
  unfold Rooted.EdgeCount at h
  omega

/-- For a fixed piece the price of an additional negative occurrence is
exactly 69 edges, regardless of the choice of hinges. -/
theorem piece_difference {m p k r m' k' r' : ℕ}
    (h : Rooted.EdgeCount m p k r) (h' : Rooted.EdgeCount m' p k' r') (hle : r ≤ r') :
    m' = m + 69*(r'-r) := by
  have h₁ := (piece_edge_count h).2.2.2
  have h₂ := (piece_edge_count h').2.2.2
  omega

/-- Lemma 5.3 with the exact size and a bound in terms of the input alone. -/
theorem lemma_5_3_count {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V] (C : DLP.Complex V),
    N ≤ Fintype.card V → Conditions C ρ h h →
    ∀ P ⊆ C.graph.edgeFinset, DLP.PaperD.Div3 P → P.card ≤ 12 →
    ∀ (Z : Finset V) (Q : SimpleGraph V) [DecidableRel Q.Adj],
    (Z.card : ℝ) ≤ h*C.order → (∀ v, (Q.degree v : ℝ) ≤ h*C.order/2) →
    ∃ A : Finset (Sym2 V), (∃ k r, k ≤ 16741*P.card ∧
        3*k = P.card + 6*r ∧ A.card = 15*k + 39*r ∧ A.card ≤ 54*k ∧
        2*A.card + 13*P.card = 69*k ∧ A.card = 5*P.card + 69*r) ∧
      A.card ≤ 577558*P.card ∧ Disjoint A (P ∪ Q.edgeFinset) ∧
      (∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) A F) ∧
      (∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ P) F) ∧
      ∀ e ∈ A, ∀ v ∈ e, v ∈ Z → ∃ f ∈ P, v ∈ f := by
  obtain ⟨r,hpos,_,N,H⟩ := piece_supply_exact hr hr'
  refine ⟨r/2,half_pos hpos,N,?_⟩
  intro V _ C hn hc P hP hdiv hsize Z Q _ hz hq
  let b := ⌊r/2*C.order/2⌋₊
  have hb : ∀ v, (Q.neighborFinset v).card ≤ b := fun v => by
    rw [card_neighborFinset_eq_degree]
    exact Nat.le_floor (hq v)
  have hsum : (Z.card : ℝ)+b ≤ r*C.order := by
    have hle : (b:ℝ) ≤ r/2*C.order/2 := Nat.floor_le (by have := C.order_nonneg; positivity)
    linarith [mul_nonneg hpos.le C.order_nonneg]
  obtain ⟨A,ha,hd,⟨hp,h₁,h₂⟩,hf⟩ := H V C hn hc.dense (by linarith) (by linarith) hc.2.1
    P hsize hP hdiv Q b Z hb hsum
  obtain ⟨⟨k,r,hk,he⟩,hbnd⟩ := ha
  refine ⟨A,⟨k,r,hk,he.1,piece_edge_count he⟩,hbnd,disjoint_union_right.mpr ⟨hp,hd⟩,h₁,h₂,?_⟩
  intro e he v hv hz'
  have h := (hf e he v hv).resolve_right (not_not.mpr hz')
  simpa [TypedTriangle.support] using h

end PaperE
end

#print axioms DLP.PaperD.Below.physical_hinges_exact
#print axioms DLP.PaperD.Below.Rooted.apex_and_move_exact
#print axioms DLP.PaperD.Below.Rooted.root_absorber_exact
#print axioms DLP.PaperD.Below.Rooted.certificate_absorber_exact
#print axioms DLP.PaperD.Below.piece_supply_exact
#print axioms PaperE.piece_edge_count
#print axioms PaperE.piece_difference
#print axioms PaperE.lemma_5_3_count
