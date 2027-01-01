import Hinges
import PublishedLeeInduced

noncomputable section
open Classical
namespace DLP.PaperD.Below
open Finset SimpleGraph TypedTriangle Published.Lee Rooted Round11 Round14
open PartitionedTriangleAbsorption.BlowupB PartitionedTriangleAbsorption.OnePart
open NashWilliams18
set_option maxHeartbeats 460000

variable {V : Type} [Fintype V]

lemma retained_geometry (C : Complex V) (S : Finset V)
    {ρ h d η : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hh : 0 ≤ h)
    (hs : h ≤ ρ/16) (hd : C.Dense d η) (hd' : d ≤ 1/4+h) (he : η ≤ h)
    (hc : cutBound C ρ) (hn : 0 < C.order)
    (hW : (1-h)*C.order ≤ (inducedComplex C S).order) :
    (inducedComplex C S).Dense (1/4+4*h) (2*h) ∧
      (∀ S', (cutSize (inducedComplex C S).graph S' : ℝ) <
        (1-ρ/2)*(inducedComplex C S).order^2/4) := by
  let J := inducedComplex C S
  let f := sliceEmbedding S
  have hf : ∀ u v, J.graph.Adj u v ↔ C.graph.Adj (f u) (f v) := fun _ _ => Iff.rfl
  have hmn : J.order ≤ C.order := by
    unfold Complex.order
    exact_mod_cast Fintype.card_le_of_injective f f.injective
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u
    have hdeg : C.degree (f u) + J.order ≤ J.degree u + C.order := by
      have heq : C.nbrs (f u) = C.graph.neighborFinset (f u) := by ext; simp
      have heq' : J.nbrs u = J.graph.neighborFinset u := by ext; simp
      unfold Complex.degree Complex.order
      rw [heq,heq',card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
      exact_mod_cast degree_under_embedding J.graph C.graph f hf u
    have hbound := mul_le_mul_of_nonneg_right hd' hn.le
    have hmul := mul_le_mul_of_nonneg_left hmn (show 0 ≤ 3/4-4*h by linarith)
    change _ * J.order ≤ J.degree u
    change (1-h)*C.order ≤ J.order at hW
    linarith only [hd.degree (f u),hdeg,hbound,hmul,hW,mul_nonneg hh hn.le]
  · intro u v huv
    have hsub : (J.missing u v).map f ⊆ C.missing (f u) (f v) := by
      intro w hw
      obtain ⟨w,hpre,rfl⟩ := mem_map.mp hw
      obtain ⟨hw',hn⟩ := mem_sdiff.mp hpre
      obtain ⟨hu,hv⟩ := J.mem_common.mp hw'
      refine mem_sdiff.mpr ⟨C.mem_common.mpr ⟨hu,hv⟩,?_⟩
      intro h
      apply hn
      apply J.mem_link.mpr
      apply (inducedComplex_face C S _).mpr
      rw [map_insert,map_insert,map_singleton]
      exact C.mem_link.mp h
    have ha := card_le_card hsub
    rw [card_map] at ha
    have hb : C.order ≤ 2*J.order := by
      change (1-h)*C.order ≤ J.order at hW
      linarith [mul_le_mul_of_nonneg_right (show h ≤ 1/2 by linarith) hn.le]
    refine (Nat.cast_le.mpr ha).trans ((hd.missing _ _ ((hf _ _).mp huv)).trans ?_)
    change η*C.order ≤ 2*h*J.order
    linarith only [mul_le_mul_of_nonneg_right he hn.le,mul_le_mul_of_nonneg_left hb hh]
  · intro T
    have hcut := move_cut J.graph C.graph f ∅ (fun u v h _ => (hf _ _).mp h) T (T.map f)
      (fun u => by simp)
    rw [card_empty,add_zero] at hcut
    refine lt_of_le_of_lt ((Nat.cast_le.mpr hcut).trans (hc _)) ?_
    have hw := pow_le_pow_left₀ (show 0 ≤ (1-h)*C.order from
      mul_nonneg (by linarith) hn.le) hW 2
    rw [mul_pow] at hw
    have hr : 1-ρ < (1-ρ/2)*(1-h)^2 := by
      have hl : 0 ≤ (1-ρ/2)*h^2 := mul_nonneg (by linarith) (sq_nonneg _)
      nlinarith [mul_nonneg hρ.le hh]
    have h₁ := mul_lt_mul_of_pos_right hr (sq_pos_of_pos hn)
    have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1-ρ/2 by linarith)
    linarith only [h₁,h₂]

abbrev EvenPiece (P : Finset (Sym2 V)) := Div3 P

def cost : ℕ := 16741 * 12
def size : ℕ := cost * 1518

def PieceSupply (ρ h : ℝ) (N : ℕ) :=
  ∀ (V : Type) [Fintype V] (C : Complex V) {d η : ℝ},
    N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
    ∀ (P : Finset (Sym2 V)), P.card ≤ 12 → P ⊆ C.graph.edgeFinset → EvenPiece P →
    ∀ (D : SimpleGraph V) [DecidableRel D.Adj] (b : ℕ) (S : Finset V),
      (∀ v, (D.neighborFinset v).card ≤ b) → (S.card : ℝ)+b ≤ h*C.order →
      ∃ A : Finset (Sym2 V), A.card ≤ size ∧ Disjoint A D.edgeFinset ∧
        IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) A P ∧
        (∀ e ∈ A, ∀ v ∈ e, v ∈ support P ∨ v ∉ S)

omit [Fintype V] in
lemma mapped_filter {W : Type} (f : W ↪ V) (P : Finset (Sym2 W)) (u : W) :
    (P.map f.sym2Map).filter (fun e => f u ∈ e) =
      (P.filter (fun e => u ∈ e)).map f.sym2Map := by
  rw [filter_map]
  apply congrArg (Finset.map f.sym2Map)
  apply filter_congr
  intro e _
  induction e using Sym2.ind with
  | _ a b => simp [Sym2.mem_iff,f.injective.eq_iff]

lemma support_card_bound (P : Finset (Sym2 V)) : (support P).card ≤ 2*P.card := by
  have hsub : support P ⊆ P.biUnion Sym2.toFinset := by
    intro v hv
    obtain ⟨e,he,hm⟩ := (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨e,he,by simpa using hm⟩
  rw [mul_comm]
  refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro e _
  induction e using Sym2.ind with
  | _ a b =>
    have he : (s(a,b)).toFinset = {a,b} := by ext; simp [Sym2.mem_iff]
    rw [he]
    exact card_le_two

#print axioms retained_geometry



lemma pull_piece (C : Complex V) (S : Finset V) (P : Finset (Sym2 V))
    (hP : P ⊆ C.graph.edgeFinset) (hE : EvenPiece P) (hS : support P ⊆ S) :
    ∃ L : Finset (Sym2 ↥S), L.map (sliceEmbedding S).sym2Map = P ∧ L.card = P.card ∧
      L ⊆ (inducedComplex C S).graph.edgeFinset ∧ EvenPiece L := by
  let f := sliceEmbedding S
  let J := inducedComplex C S
  let L := J.graph.edgeFinset.filter (fun e => f.sym2Map e ∈ P)
  have h : L.map f.sym2Map = P := by
    ext e
    constructor
    · intro he
      obtain ⟨a,ha,rfl⟩ := mem_map.mp he
      exact (mem_filter.mp ha).2
    · intro he
      have hs (v) (hv : v ∈ e) : v ∈ S :=
        hS (mem_filter.mpr ⟨mem_univ _,e,he,hv⟩)
      induction e using Sym2.ind with
      | _ u v =>
        let x : ↥S := ⟨u,hs u (by simp)⟩
        let y : ↥S := ⟨v,hs v (by simp)⟩
        have ha : J.graph.Adj x y := (show C.graph.Adj u v from mem_edgeFinset.mp (hP he))
        exact mem_map.mpr ⟨s(x,y),mem_filter.mpr ⟨mem_edgeFinset.mpr ha,he⟩,rfl⟩
  have hc : L.card = P.card := by rw [← h,card_map]
  refine ⟨L,h,hc,filter_subset _ _,by rw [hc]; exact hE.1,?_⟩
  intro u
  have he := hE.2 (f u)
  rwa [← h,mapped_filter,card_map] at he

private lemma lift_piece_with (R : ℕ → Prop) (C : Complex V) (S : Finset V) (P : Finset (Sym2 V))
    (L : Finset (Sym2 ↥S)) (hl : L.map (sliceEmbedding S).sym2Map = P)
    (D : SimpleGraph V) [DecidableRel D.Adj] (b : ℕ)
    (hb : ∀ v, (D.neighborFinset v).card ≤ b)
    (ha : ∀ B : Finset (Sym2 ↥S), (∀ u, degIn B u ≤ b) →
      ∃ J, IsAbsorber (TypedEncoding.host (inducedComplex C S))
        (TypedEncoding.types (inducedComplex C S)) J L ∧ Disjoint J B ∧ R J.card) :
    ∃ A : Finset (Sym2 V), R A.card ∧ Disjoint A D.edgeFinset ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) A P ∧
      ∀ e ∈ A, ∀ v ∈ e, v ∈ S := by
  let f := sliceEmbedding S
  let B := univ.filter (fun e => f.sym2Map e ∈ D.edgeFinset)
  have hB (u) : degIn B u ≤ b := by
    have hs : B.map f.sym2Map ⊆ D.edgeFinset := by
      intro e he
      obtain ⟨a,ha,rfl⟩ := mem_map.mp he
      exact (mem_filter.mp ha).2
    have h := card_le_card (filter_subset_filter (fun e => f u ∈ e) hs)
    rw [mapped_filter,card_map,← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree] at h
    exact h.trans (hb (f u))
  obtain ⟨A,⟨hdis,⟨D₁,h₁⟩,⟨D₂,h₂⟩⟩,hAB,hc⟩ := ha B hB
  refine ⟨A.map f.sym2Map,by rwa [card_map],?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro e he hd
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    exact Finset.disjoint_left.mp hAB ha (mem_filter.mpr ⟨mem_univ _,hd⟩)
  · rw [← hl]
    change IsAbsorber _ _ _ (L.map f.sym2Map)
    refine ⟨by rwa [disjoint_map],⟨_,inducedComplex_decomposition C S h₁⟩,?_⟩
    rw [← map_union]
    have hinst : (fun a b : ↥S => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq ↥S) :=
      Subsingleton.elim _ _
    rw [hinst] at h₂
    exact ⟨_,inducedComplex_decomposition C S h₂⟩
  · intro e he v hv
    obtain ⟨a,_,rfl⟩ := mem_map.mp he
    induction a using Sym2.ind with
    | _ x y =>
      change v ∈ s(f x,f y) at hv
      rcases Sym2.mem_iff.mp hv with rfl|rfl
      · exact x.property
      · exact y.property
lemma lift_piece (C : Complex V) (S : Finset V) (P : Finset (Sym2 V))
    (L : Finset (Sym2 ↥S)) (hl : L.map (sliceEmbedding S).sym2Map = P)
    (D : SimpleGraph V) [DecidableRel D.Adj] (b : ℕ)
    (hb : ∀ v, (D.neighborFinset v).card ≤ b)
    (ha : ∀ B : Finset (Sym2 ↥S), (∀ u, degIn B u ≤ b) →
      ∃ J, IsAbsorber (TypedEncoding.host (inducedComplex C S))
        (TypedEncoding.types (inducedComplex C S)) J L ∧ Disjoint J B ∧ J.card ≤ size) :
    ∃ A : Finset (Sym2 V), A.card ≤ size ∧ Disjoint A D.edgeFinset ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) A P ∧
      ∀ e ∈ A, ∀ v ∈ e, v ∈ S := by
  exact lift_piece_with (fun n => n ≤ size) C S P L hl D b hb ha

lemma absorb_in_slice (J : Complex V) {ρ h α n M : ℝ}
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hh : 0 < h) (hs : h ≤ ρ^2/1000000000)
    (hα : 0 < α) (hmul : M = 2^105) (hMp : 0 < M) (hαh : 64*h*M ≤ α)
    (hαh' : 64*h ≤ α) (hR : 112*(cost : ℝ)+40 ≤ n*h)
    (h2 : n ≤ 2*J.order) (hJ : 0 < J.order)
    (hjd : J.Dense (1/4+4*h) (2*h))
    (hjc : ∀ T, (cutSize J.graph T : ℝ) < (1-ρ/2)*J.order^2/4)
    (ha : Apex (TypedEncoding.host J) (TypedEncoding.types J) α)
    (hm : Move (TypedEncoding.host J) (TypedEncoding.types J) α 15)
    (L : Finset (Sym2 V)) (hsize : L.card ≤ 12) (hL : L ⊆ J.graph.edgeFinset) (hE : Div3 L)
    (b : ℕ) (hb' : (b : ℝ) ≤ h*n) (B : Finset (Sym2 V)) (hB : ∀ u, degIn B u ≤ b) :
    ∃ A, IsAbsorber (TypedEncoding.host J) (TypedEncoding.types J) A L ∧
      Disjoint A B ∧ A.card ≤ size := by
  have hdeg (u) : (3/4-4*h)*J.order ≤ (J.graph.degree u : ℝ) := by
    have heq : J.nbrs u = J.graph.neighborFinset u := by ext; simp
    have hh' : (1-(1/4+4*h))*J.order ≤ J.degree u := hjd.degree u
    unfold Complex.degree at hh'
    rw [heq,card_neighborFinset_eq_degree] at hh'
    linarith only [hh']
  have cert := certificate_of_cut J.graph hr hr' hh.le hs
    (by unfold Complex.order at hJ; exact_mod_cast hJ) hdeg hjc L
    (fun _ h => mem_edgeFinset.mp (hL h)) hE
  have cert' : PhysCostZ part1 triFam J.graph (indZ L) cost := by
    obtain ⟨ι,fi,t,c,hc',hb'⟩ := cert
    refine ⟨ι,fi,t,c,hc',hb'.trans ?_⟩
    unfold cost
    exact_mod_cast Nat.mul_le_mul_left 16741 hsize
  have hsL : ((support L).card : ℝ) ≤ 24 := by
    exact_mod_cast (show (support L).card ≤ 24 from
      (support_card_bound L).trans (by omega))
  have h₁ : ((support L).card : ℝ)+112*cost+3+4*b < α*J.order := by
    linarith only [hR,hb',hsL,mul_le_mul_of_nonneg_right hαh' hJ.le,
      mul_le_mul_of_nonneg_left h2 hh.le,mul_pos hh hJ]
  have h₂ : (((support L).card : ℝ)+112*cost+16+5*b)*M ≤ α/2*J.order := by
    have hx : ((support L).card : ℝ)+112*cost+16+5*b ≤ 12*h*J.order := by

      linarith only [hsL,hR,hb',mul_le_mul_of_nonneg_left h2 hh.le]
    refine (mul_le_mul_of_nonneg_right hx hMp.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hαh hJ.le,mul_pos hα hJ]
  rw [hmul] at h₂
  obtain ⟨A,hA,hdis,_,ha⟩ := certificate_absorber J hα ha hm B b hB L cost cert'
    (support L) (inside_support _) h₁ h₂
  exact ⟨A,hA,hdis,ha⟩

#print axioms absorb_in_slice


/-- Quantitative version with the actual length and negative count retained. -/
def PieceCount (p m : ℕ) : Prop :=
  (∃ k r, k ≤ 16741*p ∧ EdgeCount m p k r) ∧ m ≤ 577558*p

lemma absorb_in_slice_exact (J : Complex V) {ρ h α n M : ℝ}
    (hr : 0 < ρ) (hr' : ρ ≤ 1) (hh : 0 < h) (hs : h ≤ ρ^2/1000000000)
    (hα : 0 < α) (hmul : M = 2^105) (hMp : 0 < M) (hαh : 64*h*M ≤ α)
    (hαh' : 64*h ≤ α) (hR : 112*(cost : ℝ)+40 ≤ n*h)
    (h2 : n ≤ 2*J.order) (hJ : 0 < J.order)
    (hjd : J.Dense (1/4+4*h) (2*h))
    (hjc : ∀ T, (cutSize J.graph T : ℝ) < (1-ρ/2)*J.order^2/4)
    (ha : Apex (TypedEncoding.host J) (TypedEncoding.types J) α)
    (hm : TrackedMove true (TypedEncoding.host J) (TypedEncoding.types J) α 15)
    (L : Finset (Sym2 V)) (hsize : L.card ≤ 12) (hL : L ⊆ J.graph.edgeFinset) (hE : Div3 L)
    (b : ℕ) (hb' : (b : ℝ) ≤ h*n) (B : Finset (Sym2 V)) (hB : ∀ u, degIn B u ≤ b) :
    ∃ A, IsAbsorber (TypedEncoding.host J) (TypedEncoding.types J) A L ∧
      Disjoint A B ∧ PieceCount L.card A.card := by
  have hdeg (u) : (3/4-4*h)*J.order ≤ (J.graph.degree u : ℝ) := by
    have heq : J.nbrs u = J.graph.neighborFinset u := by ext; simp
    have hh' : (1-(1/4+4*h))*J.order ≤ J.degree u := hjd.degree u
    unfold Complex.degree at hh'
    rw [heq,card_neighborFinset_eq_degree] at hh'
    linarith only [hh']
  have cert := certificate_of_cut J.graph hr hr' hh.le hs
    (by unfold Complex.order at hJ; exact_mod_cast hJ) hdeg hjc L
    (fun _ h => mem_edgeFinset.mp (hL h)) hE
  have hk : ((16741 * L.card : ℕ) : ℝ) ≤ cost :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left 16741 hsize)
  have hsL : ((support L).card : ℝ) ≤ 24 := by
    exact_mod_cast (show (support L).card ≤ 24 from
      (support_card_bound L).trans (by omega))
  have h₁ : ((support L).card : ℝ)+112*cost+3+4*b < α*J.order := by
    linarith only [hR,hb',hsL,mul_le_mul_of_nonneg_right hαh' hJ.le,
      mul_le_mul_of_nonneg_left h2 hh.le,mul_pos hh hJ]
  have h₂ : (((support L).card : ℝ)+112*cost+16+5*b)*M ≤ α/2*J.order := by
    have hx : ((support L).card : ℝ)+112*cost+16+5*b ≤ 12*h*J.order := by

      linarith only [hsL,hR,hb',mul_le_mul_of_nonneg_left h2 hh.le]
    refine (mul_le_mul_of_nonneg_right hx hMp.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hαh hJ.le,mul_pos hα hJ]
  rw [hmul] at h₂
  obtain ⟨A,hA,hdis,_,k,r,hk',he⟩ := certificate_absorber_exact J hα ha hm B b hB L
    (16741*L.card) cert (support L) (inside_support _)
    (by linarith only [h₁,hk]) (by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h₂
      linarith only [hk])
  refine ⟨A,hA,hdis,⟨k,r,hk',he⟩,?_⟩
  have := he.2.2.2
  omega

def CountedSupply (ρ h : ℝ) (N : ℕ) :=
  ∀ (V : Type) [Fintype V] (C : Complex V) {d η : ℝ},
    N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
    ∀ (P : Finset (Sym2 V)), P.card ≤ 12 → P ⊆ C.graph.edgeFinset → EvenPiece P →
    ∀ (D : SimpleGraph V) [DecidableRel D.Adj] (b : ℕ) (S : Finset V),
      (∀ v, (D.neighborFinset v).card ≤ b) → (S.card : ℝ)+b ≤ h*C.order →
      ∃ A : Finset (Sym2 V), PieceCount P.card A.card ∧ Disjoint A D.edgeFinset ∧
        IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) A P ∧
        (∀ e ∈ A, ∀ v ∈ e, v ∈ support P ∨ v ∉ S)

set_option maxHeartbeats 1000000 in
theorem piece_supply_exact {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ρ/16 ∧ ∃ N : ℕ, CountedSupply ρ h N := by
  obtain ⟨α,hα,hα',N,hN⟩ := apex_and_move_exact (half_pos hr) (by linarith)
  let M := (2 : ℝ)^105
  let h := min (ρ^2/1000000000) (α/(64*M))
  have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hMp : 0 < M := by linarith
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hs : h ≤ ρ^2/1000000000 := min_le_left _ _
  have hρ : h ≤ ρ/16 := by nlinarith only [hs,hr,hr']
  have hαh : 64*h*M ≤ α := by
    have hx := (le_div_iff₀ (by positivity : 0 < 64*M)).mp
      (show h ≤ α/(64*M) from min_le_right _ _)
    linarith only [hx]
  have hαh' : 64*h ≤ α := by linarith only [hαh,mul_le_mul_of_nonneg_left hM hh.le]
  let R : ℝ := 112*cost+40
  refine ⟨h,hh,hρ,max (2*N) ⌈R/h⌉₊,?_⟩
  intro V _ C d η hn hd hd' he hc P hsize hP hdiv D _ b Z hb hZ
  have hR : R ≤ C.order*h := (div_le_iff₀ hh).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have hn₀ : 0 < C.order := lt_of_lt_of_le
    (by unfold R; positivity : 0 < R/h) ((div_le_iff₀ hh).mpr hR)
  let S := (univ \ Z) ∪ support P
  let J := inducedComplex C S
  have hW : (1-h)*C.order ≤ J.order := by
    have hs' : C.order - Z.card ≤ J.order := by
      have hl := card_le_card (show univ \ Z ⊆ S from subset_union_left)
      rw [card_sdiff_of_subset (subset_univ _),card_univ] at hl
      have hl' : (Fintype.card V : ℝ) ≤ (S.card : ℝ)+Z.card := by
        exact_mod_cast (show Fintype.card V ≤ S.card+Z.card by omega)
      change _ ≤ (Fintype.card ↥S : ℝ)
      rw [Fintype.card_coe]
      unfold Complex.order
      linarith only [hl']
    linarith only [hs',hZ,Nat.cast_nonneg (α := ℝ) b]
  have h2 : C.order ≤ 2*J.order := by
    linarith only [hW,mul_le_mul_of_nonneg_right (show h ≤ 1/2 by linarith only [hρ,hr']) hn₀.le]
  have hJ : 0 < J.order := by linarith only [h2,hn₀]
  have hNJ : N ≤ Fintype.card ↥S := by
    have ht : 2*(N : ℝ) ≤ C.order := by
      unfold Complex.order
      exact_mod_cast (le_max_left _ _).trans hn
    have hx : (N : ℝ) ≤ J.order := by linarith only [ht,h2]
    unfold Complex.order at hx
    exact_mod_cast hx
  obtain ⟨hjd,hjc⟩ := retained_geometry C S hr hr' hh.le hρ hd hd' he hc hn₀ hW
  have hi : (fun a b : ↥S => a.instDecidableEq b) = (fun a b => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  try rw [hi] at hjd
  try rw [hi] at hjc
  obtain ⟨ha,hm⟩ := hN _ J hNJ hjd (by linarith only [hαh',hh]) (by linarith only [hαh',hh]) (fun T => (hjc T).le)
  obtain ⟨L,hl,hcL,hL,hE⟩ := pull_piece C S P hP hdiv subset_union_right
  have hb' : (b : ℝ) ≤ h*C.order := by linarith only [hZ,Nat.cast_nonneg (α := ℝ) Z.card]
  have hu := absorb_in_slice_exact J hr hr' hh hs hα (M := M) (n := C.order) rfl hMp hαh hαh' hR h2 hJ
    hjd hjc ha hm L (hcL.le.trans hsize) hL hE b hb'
  rw [hcL] at hu
  obtain ⟨A,hA,hdis,hab,hv⟩ := lift_piece_with (PieceCount P.card) C S P L hl D b hb hu
  refine ⟨A,hA,hdis,hab,?_⟩
  intro e he v hve
  rcases mem_union.mp (hv e he v hve) with h|h
  · exact Or.inr (mem_sdiff.mp h).2
  · exact Or.inl h

theorem piece_supply {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ρ/16 ∧ ∃ N : ℕ, PieceSupply ρ h N := by
  obtain ⟨h,hh,hs,N,H⟩ := piece_supply_exact hr hr'
  refine ⟨h,hh,hs,N,?_⟩
  intro V _ C d η hn hd hd' he hc P hsize hP hdiv D _ b Z hb hZ
  obtain ⟨A,ha,hdis,hab,hv⟩ := H V C hn hd hd' he hc P hsize hP hdiv D b Z hb hZ
  refine ⟨A,ha.2.trans ?_,hdis,hab,hv⟩
  exact (Nat.mul_le_mul_left 577558 hsize).trans (by decide)

#print axioms piece_supply_exact
#print axioms piece_supply

theorem simultaneous {ρ h : ℝ} {N : ℕ} (hs : PieceSupply ρ h N)
    (C : Complex V) {d η : ℝ}
    (hn : N ≤ Fintype.card V) (hd : C.Dense d η) (hd' : d ≤ 1/4+h)
    (he : η ≤ h) (hc : cutBound C ρ)
    {I : Type} (W : Finset I) (P : I → Finset (Sym2 V))
    (hp : ∀ i ∈ W, (P i).card ≤ 12 ∧ P i ⊆ C.graph.edgeFinset ∧ Div3 (P i))
    (D : SimpleGraph V) [DecidableRel D.Adj] (b R K B : ℕ) (hK : 0 < K)
    (hD : ∀ v, (D.neighborFinset v).card ≤ b)
    (hR : ∀ v, (W.filter (fun i => v ∈ support (P i))).card ≤ R)
    (hcap : 2*size*W.card ≤ K*B)
    (hsmall : (B : ℝ) + (↑(b+size*(R+K)) : ℝ) ≤ h*C.order) :
    ∃ A : I → Finset (Sym2 V),
      (∀ i ∈ W, (A i).card ≤ size ∧ Disjoint (A i) D.edgeFinset ∧
        IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (A i) (P i)) ∧
      (W : Set I).PairwiseDisjoint A ∧
      ∀ v, ((protectEdges D (W.biUnion A)).neighborFinset v).card ≤ b+size*(R+K) := by
  refine place_bounded_piece_family W (fun i => support (P i)) (fun i A =>
    IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) A (P i))
    D b R K B size hK hD hR hcap ?_
  intro i hi used _ S hu hS
  obtain ⟨hn',hm,hdiv⟩ := hp i hi
  obtain ⟨A,hA,hdis,hab,hv⟩ := hs V C hn hd hd' he hc (P i) hn' hm hdiv used _ S hu
    (le_trans (add_le_add_left (Nat.cast_le.mpr hS) _) hsmall)
  exact ⟨A,hA,hdis,hab,absorber_edges_no_loops hab,hv⟩

#print axioms simultaneous


end DLP.PaperD.Below

/- Adapted from R11OrdinaryRouting, R11CappedRouting and R11CatalogueConflicts.
   No fourth neighbour is prescribed in a four-edge path. -/
namespace DLP.Round11
open Finset SimpleGraph TypedTriangle
section
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma fresh_pair_cut (C : Complex V) {d : ℝ}
    (hd : ∀ u, (1-d)*C.order ≤ C.degree u)
    (S : Finset V) (hs : (S.card : ℝ) < (1-2*d)*C.order) (a b : V) :
    ∃ x, x ∉ S ∧ C.graph.Adj a x ∧ C.graph.Adj b x := by
  have hl : C.degree a + C.degree b - C.order ≤ (C.common a b).card :=
    card_inter_lower _ _
  have hh : S.card < (C.common a b).card := by
    exact Nat.cast_lt.mp (by linarith only [hl,hd a,hd b,hs] :
      (S.card : ℝ) < (C.common a b).card)
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hh
  exact ⟨x,hx',C.mem_common.mp hx⟩



/-- A single four-edge route for R11 §4. Its three internal vertices avoid
the supplied set and its edges avoid the previously used graph. -/
theorem fresh_four_edge_path_cut (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (used : SimpleGraph V) [DecidableRel used.Adj] (S : Finset V) (D : ℕ)
    (hused : ∀ u, (used.neighborFinset u).card ≤ D)
    (hspace : (S.card : ℝ)+2*D+4 < (1-2*d₁)*C.order)
    (u v : V) (huv : u ≠ v) :
    ∃ x y z, x ∉ S ∧ y ∉ S ∧ z ∉ S ∧ [u,x,y,z,v].Nodup ∧
      C.graph.Adj u x ∧ C.graph.Adj x y ∧ C.graph.Adj y z ∧ C.graph.Adj z v ∧
      ¬ used.Adj u x ∧ ¬ used.Adj x y ∧ ¬ used.Adj y z ∧ ¬ used.Adj z v := by
  classical
  let T := insert u (insert v S)
  have hT : (T.card : ℝ) ≤ (S.card : ℝ)+2 := by
    have h : T.card ≤ S.card+2 := by
      dsimp [T]
      have h₁ := card_insert_le u (insert v S)
      have h₂ := card_insert_le v S
      omega
    exact_mod_cast h
  obtain ⟨y,hy,_,_⟩ := fresh_pair_cut C hdegree T
    (by linarith [show 0 ≤ (D : ℝ) by positivity]) u u
  let U := insert y T
  have hU : (U.card : ℝ) ≤ (S.card : ℝ)+3 := by
    have h : (U.card : ℝ) ≤ (T.card : ℝ)+1 := by exact_mod_cast card_insert_le y T
    linarith
  have hexclude (P : Finset V) (hP : (P.card : ℝ) ≤ S.card+4) (a b : V) :
      ((P ∪ used.neighborFinset a ∪ used.neighborFinset b).card : ℝ) <
        (1-2*d₁)*C.order := by
    have h₁ : (((P ∪ used.neighborFinset a ∪ used.neighborFinset b).card : ℕ) : ℝ) ≤
        ((P ∪ used.neighborFinset a).card : ℝ)+(used.neighborFinset b).card := by
      exact_mod_cast card_union_le (P ∪ used.neighborFinset a) (used.neighborFinset b)
    have h₂ : (((P ∪ used.neighborFinset a).card : ℕ) : ℝ) ≤
        (P.card : ℝ)+(used.neighborFinset a).card := by
      exact_mod_cast card_union_le P (used.neighborFinset a)
    have ha : ((used.neighborFinset a).card : ℝ) ≤ D := by exact_mod_cast hused a
    have hb : ((used.neighborFinset b).card : ℝ) ≤ D := by exact_mod_cast hused b
    linarith
  obtain ⟨x,hx,hux,hyx⟩ := fresh_pair_cut C hdegree
    (U ∪ used.neighborFinset u ∪ used.neighborFinset y)
    (hexclude U (by linarith) u y) u y
  let W := insert x U
  have hW : (W.card : ℝ) ≤ (S.card : ℝ)+4 := by
    have h : (W.card : ℝ) ≤ (U.card : ℝ)+1 := by exact_mod_cast card_insert_le x U
    linarith
  obtain ⟨z,hz,hyz,hvz⟩ := fresh_pair_cut C hdegree
    (W ∪ used.neighborFinset y ∪ used.neighborFinset v)
    (hexclude W hW y v) y v
  simp only [W, U, T, mem_union, mem_insert, SimpleGraph.mem_neighborFinset,
    not_or] at hx hy hz
  obtain ⟨⟨⟨hxy,hxu,hxv,hxS⟩,hux'⟩,hyx'⟩ := hx
  obtain ⟨hyu,hyv,hyS⟩ := hy
  obtain ⟨⟨⟨hzx,hzy,hzu,hzv,hzS⟩,hyz'⟩,hvz'⟩ := hz
  refine ⟨x,y,z,hxS,hyS,hzS,?_,hux,hyx.symm,hyz,hvz.symm,hux',
    fun h => hyx' h.symm,hyz',fun h => hvz' h.symm⟩
  simp [huv, hxy, hxv, hyv, hzv,
    Ne.symm hxu, Ne.symm hyu, Ne.symm hzu, Ne.symm hzy, Ne.symm hzx]

end
section
variable {V I : Type*} [Fintype V]
omit [Fintype V] in
private theorem FourEdgeRoute.aux_card_cut (p : FourEdgeRoute V) : p.aux.card ≤ 3 := by
  exact (card_insert_le _ _).trans (by
    have := card_insert_le p.y ({p.z} : Finset V)
    simp only [card_singleton] at this
    omega)

omit [Fintype V] in
private theorem FourEdgeRoute.auxUses_le_one_cut (p : FourEdgeRoute V)
    (h : [p.u,p.x,p.y,p.z,p.v].Nodup) (w : V) : p.auxUses w ≤ 1 := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at h
  unfold FourEdgeRoute.auxUses
  split_ifs <;> simp_all

omit [Fintype V] in
private theorem FourEdgeRoute.auxUses_zero_cut (p : FourEdgeRoute V) (w : V) (h : w ∉ p.aux) :
    p.auxUses w = 0 := by
  simp only [FourEdgeRoute.aux,mem_insert,mem_singleton,not_or] at h
  simp [FourEdgeRoute.auxUses,h.1,h.2.1,h.2.2]

set_option maxHeartbeats 2400000 in
/-- Route a catalogue of edges with bounded auxiliary usage, disjoint
physical edges and disjoint auxiliaries within specified conflicts.
Only the fixed forbidden vertices and the conflicting earlier paths
enter the exclusions beyond the common cap and used graph. -/
theorem capped_four_edge_routes_cut (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (D : SimpleGraph V) [DecidableRel D.Adj] (s : Finset I) (u v : I → V)
    (avoid : I → Finset V) (conflict : I → Finset I)
    (hsymm : ∀ i j, j ∈ conflict i → i ∈ conflict j)
    (d R K B L J : ℕ) (hK : 0 < K) (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hroots : ∀ w, (∑ i ∈ s, ((if w = u i then 1 else 0) + (if w = v i then 1 else 0))) ≤ R)
    (hends : ∀ i ∈ s, u i ≠ v i) (havoid : ∀ i ∈ s, (avoid i).card ≤ L)
    (hconf : ∀ i ∈ s, (conflict i).card ≤ J) (hcap : 3*s.card ≤ K*B)
    (hspace : (B : ℝ)+L+3*J+2*(d+R+2*K)+4 < (1-2*d₁)*C.order) :
    ∃ p : I → FourEdgeRoute V,
      (∀ i ∈ s, (p i).u = u i ∧ (p i).v = v i ∧ [(p i).u,(p i).x,(p i).y,(p i).z,(p i).v].Nodup ∧
        (p i).edges ⊆ C.graph.edgeFinset ∧ Disjoint (p i).edges D.edgeFinset ∧ Disjoint (p i).aux (avoid i)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (p i).edges (p j).edges) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → j ∈ conflict i → Disjoint (p i).aux (p j).aux) ∧
      (∀ w, (∑ i ∈ s, (p i).auxUses w) ≤ K) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i => ⟨u i,u i,u i,u i,v i⟩,by simp,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    have hroot' w : (∑ j ∈ s, ((if w = u j then 1 else 0) + (if w = v j then 1 else 0))) ≤ R :=
      (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun _ _ _ => Nat.zero_le _)).trans (hroots w)
    have hcap' : 3*s.card ≤ K*B := by
      rw [card_insert_of_notMem hi] at hcap
      omega
    obtain ⟨p,hvalid,hdis,hconflict,hquota⟩ := ih hroot'
      (fun j hj => hends j (mem_insert_of_mem hj)) (fun j hj => havoid j (mem_insert_of_mem hj))
      (fun j hj => hconf j (mem_insert_of_mem hj)) hcap'
    let capped := (univ : Finset V).filter (fun w => K ≤ ∑ j ∈ s, (p j).auxUses w)
    have hcount : capped.card ≤ B :=
      Nat.le_of_mul_le_mul_left ((route_auxiliary_cap s p K).trans hcap') hK
    let near := (s ∩ conflict i).biUnion (fun j => (p j).aux)
    have hnear : near.card ≤ 3*J := by
      have hc := card_biUnion_le_card_mul (s ∩ conflict i) (fun j => (p j).aux) 3
        (fun j _ => (p j).aux_card_cut)
      exact hc.trans (by calc
        _ ≤ J*3 := Nat.mul_le_mul_right 3 ((card_le_card inter_subset_right).trans (hconf i (mem_insert_self _ _)))
        _ = _ := Nat.mul_comm _ _)
    let S := capped ∪ avoid i ∪ near
    have hS : S.card ≤ B+L+3*J := by
      exact (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add hcount (havoid i (mem_insert_self _ _)))) hnear)
    let used := Round14.protectEdges D (s.biUnion (fun j => (p j).edges))
    have hused w : (used.neighborFinset w).card ≤ d+R+2*K := by
      have he : (∑ j ∈ s, (p j).rootUses w) = ∑ j ∈ s, ((if w = u j then 1 else 0) + (if w = v j then 1 else 0)) :=
        sum_congr rfl (fun j hj => by simp [(hvalid j hj).1,(hvalid j hj).2.1,FourEdgeRoute.rootUses])
      exact (protected_routes_degree D s p w).trans (Nat.add_le_add (Nat.add_le_add (hD w)
        (he.symm ▸ hroot' w)) (Nat.mul_le_mul_left _ (hquota w)))
    have hSr : (S.card : ℝ) ≤ B+L+3*J := by exact_mod_cast hS
    obtain ⟨a,b,c,ha,hb,hc,hn,hu₁,hu₂,hu₃,hu₄,hd₁,hd₂,hd₃,hd₄⟩ :=
      fresh_four_edge_path_cut C hdegree used S (d+R+2*K) hused (by push_cast; linarith) (u i) (v i)
        (hends i (mem_insert_self _ _))
    let new : FourEdgeRoute V := ⟨u i,a,b,c,v i⟩
    have hnew : Disjoint new.aux S := by
      apply Finset.disjoint_left.mpr
      intro z hz
      simp only [new,FourEdgeRoute.aux,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hsep : Disjoint new.edges used.edgeFinset := by
      apply Finset.disjoint_left.mpr
      intro e he hf
      simp only [new,FourEdgeRoute.edges,mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hd₁ (mem_edgeFinset.mp hf)
      · exact hd₂ (mem_edgeFinset.mp hf)
      · exact hd₃ (mem_edgeFinset.mp hf)
      · exact hd₄ (mem_edgeFinset.mp hf)
    have hloops : ∀ e ∈ s.biUnion (fun j => (p j).edges), ¬e.IsDiag := by
      intro e he
      obtain ⟨j,hj,he'⟩ := mem_biUnion.mp he
      exact C.graph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp ((hvalid j hj).2.2.2.1 he'))
    obtain ⟨hDsep,hPsep⟩ := Round14.protectEdges_disjoint D _ new.edges hloops hsep
    let q := Function.update p i new
    have hq j (hj : j ∈ s) : q j = p j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
    have hqi : q i = new := Function.update_self _ _ _
    refine ⟨q,?_,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [hqi]
        refine ⟨rfl,rfl,hn,?_,hDsep,hnew.mono_right (subset_union_right.trans subset_union_left)⟩
        intro e he
        simp only [new,FourEdgeRoute.edges,mem_insert,mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact mem_edgeFinset.mpr (by assumption)
      · rw [hq j hj]
        exact hvalid j hj
    · intro j hj l hl hjl
      have hadd z (hz : z ∈ s) : Disjoint new.edges (p z).edges :=
        hPsep.mono_right (fun e he => mem_biUnion.mpr ⟨z,hz,he⟩)
      by_cases hji : j = i
      · subst j
        have hlS := (mem_insert.mp hl).resolve_left hjl.symm
        rw [hqi,hq l hlS]
        exact hadd _ hlS
      · have hjS := (mem_insert.mp hj).resolve_left hji
        by_cases hli : l = i
        · subst l
          rw [hqi,hq j hjS]
          exact (hadd _ hjS).symm
        · have hlS := (mem_insert.mp hl).resolve_left hli
          rw [hq j hjS,hq l hlS]
          exact hdis _ hjS _ hlS hjl
    · intro j hj l hl hne hrel
      have hadd z (hz : z ∈ s) (hr : z ∈ conflict i) : Disjoint new.aux (p z).aux :=
        hnew.mono_right (fun e he => mem_union_right _ (mem_biUnion.mpr ⟨z,mem_inter.mpr ⟨hz,hr⟩,he⟩))
      by_cases hji : j = i
      · subst j
        have hlS := (mem_insert.mp hl).resolve_left hne.symm
        rw [hqi,hq l hlS]
        exact hadd _ hlS hrel
      · have hjS := (mem_insert.mp hj).resolve_left hji
        by_cases hli : l = i
        · subst l
          rw [hqi,hq j hjS]
          exact (hadd _ hjS (hsymm _ _ hrel)).symm
        · have hlS := (mem_insert.mp hl).resolve_left hli
          rw [hq j hjS,hq l hlS]
          exact hconflict _ hjS _ hlS hne hrel
    · intro w
      rw [sum_insert hi,hqi,sum_congr rfl (fun j hj => by rw [hq j hj])]
      by_cases hc : w ∈ capped
      · have hnot : w ∉ new.aux := fun hw => Finset.disjoint_left.mp hnew hw
          (mem_union_left _ (mem_union_left _ hc))
        rw [new.auxUses_zero_cut w hnot,zero_add]
        exact hquota w
      · have hlt : (∑ j ∈ s, (p j).auxUses w) < K := by simpa [capped,not_le] using hc
        have hn' := new.auxUses_le_one_cut hn w
        omega



omit [Fintype V] in
private theorem edge_finset_from_nondiagonal_cut (G : Finset (Sym2 V)) (hG : ∀ e ∈ G, ¬e.IsDiag) :
    (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).edgeFinset = G := by
  ext e
  rw [SimpleGraph.mem_edgeFinset,SimpleGraph.edgeSet_fromEdgeSet,Set.mem_sdiff]
  exact ⟨fun h => h.1,fun h => ⟨h,hG e h⟩⟩

private theorem oriented_endpoint_count_cut (G : Finset (Sym2 V)) (u v : Sym2 V → V)
    (hG : ∀ e ∈ G, ¬e.IsDiag) (hends : ∀ e ∈ G, s(u e,v e) = e) (w : V) :
    (∑ e ∈ G, ((if w = u e then 1 else 0) + (if w = v e then 1 else 0))) =
      (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).degree w := by
  calc
    _ = ∑ e ∈ G, (if w ∈ e then 1 else 0) := by
      apply sum_congr rfl
      intro e he
      have hne : u e ≠ v e := by
        intro h
        have hh := hG e he
        rw [← hends e he,h] at hh
        simp at hh
      have hh : w ∈ s(u e,v e) ↔ w = u e ∨ w = v e := Sym2.mem_iff
      have hmem : w ∈ e ↔ w = u e ∨ w = v e := by simpa only [hends e he] using hh
      by_cases hu : w = u e <;> by_cases hv : w = v e <;> simp_all
    _ = (G.filter (fun e => w ∈ e)).card := by rw [← sum_filter]; simp
    _ = _ := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree,SimpleGraph.incidenceFinset_eq_filter,
        edge_finset_from_nondiagonal_cut G hG]

/-- Place all four-edge routes under the two-neighbour margin. -/
theorem route_refined_catalogue_edges_cut (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (D : SimpleGraph V) [DecidableRel D.Adj] (G : Finset (Sym2 V)) (W : Finset (Finset V))
    (hG : ∀ e ∈ G, ¬e.IsDiag) (hthree : ∀ T ∈ W, T.card = 3)
    (d R K B M : ℕ) (hK : 0 < K) (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hGdeg : ∀ w, (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).degree w ≤ R)
    (hM : ∀ e ∈ G, (catalogueThrough W e).card ≤ M) (hcap : 3*G.card ≤ K*B)
    (hspace : (B : ℝ)+12*M+2*(d+R+2*K)+4 < (1-2*d₁)*C.order) :
    ∃ p : Sym2 V → FourEdgeRoute V,
      (∀ e ∈ G, s((p e).u,(p e).v) = e ∧ [(p e).u,(p e).x,(p e).y,(p e).z,(p e).v].Nodup ∧
        (p e).edges ⊆ C.graph.edgeFinset ∧ Disjoint (p e).edges D.edgeFinset ∧ Disjoint (p e).aux (catalogueRoots W e)) ∧
      (∀ e ∈ G, ∀ f ∈ G, e ≠ f → Disjoint (p e).edges (p f).edges) ∧
      (∀ e ∈ G, ∀ f ∈ G, e ≠ f → f ∈ catalogueConflicts W e → Disjoint (p e).aux (p f).aux) ∧
      (∀ w, (∑ e ∈ G, (p e).auxUses w) ≤ K) := by
  have hrep (e : Sym2 V) : ∃ u v : V, s(u,v) = e := by
    induction e using Sym2.ind with
    | _ u v => exact ⟨u,v,rfl⟩
  choose u v hu using hrep
  have hends (e : Sym2 V) (he : e ∈ G) : u e ≠ v e := by
    intro h
    have hh := hG e he
    rw [← hu e,h] at hh
    simp at hh
  obtain ⟨p,hp,hd,hc,hq⟩ := capped_four_edge_routes_cut C hdegree D G u v
    (catalogueRoots W) (catalogueConflicts W) (catalogue_conflicts_symmetric W)
    d R K B (3*M) (3*M) hK hD
    (fun w => (oriented_endpoint_count_cut G u v hG (fun e _ => hu e) w).le.trans (hGdeg w)) hends
    (fun e he => (catalogue_route_exclusions W e M hthree (hM e he)).1)
    (fun e he => (catalogue_route_exclusions W e M hthree (hM e he)).2) hcap
    (by push_cast; linarith)
  refine ⟨p,?_,hd,hc,hq⟩
  intro e he
  obtain ⟨h₁,h₂,h⟩ := hp e he
  exact ⟨by rw [h₁,h₂,hu], h⟩


end
end DLP.Round11

namespace DLP.PaperD.Below
open Finset SimpleGraph TypedTriangle Published.Lee Rooted Round11 Round14
variable {V : Type} [Fintype V]

lemma cycle_piece {n : ℕ} (hn : n = 3 ∨ n = 6 ∨ n = 9 ∨ n = 12)
    (l : Fin n ↪ V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (ha : ∀ i, G.Adj (l i) (l (finRotate n i))) :
    let P := univ.image (fun i => s(l i,l (finRotate n i)))
    P.card ≤ 12 ∧ P ⊆ G.edgeFinset ∧ Div3 P := by
  intro P
  let E := univ.image (fun i : Fin n => s(i,finRotate n i))
  have heq : P = E.map l.sym2Map := by
    unfold P E
    rw [map_eq_image,image_image]
    rfl
  have hE : E.card = n ∧ Div3 E := by
    have h : E.card = n ∧ 3 ∣ E.card ∧ ∀ v : Fin n, 2 ∣ (E.filter (fun e => v ∈ e)).card := by
      unfold E
      rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel
    refine ⟨h.1,h.2.1,?_⟩
    intro v
    convert h.2.2 v using 1
    apply congrArg Finset.card
    ext
    simp only [mem_filter]
  refine ⟨by rw [heq,card_map,hE.1]; omega,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem_edgeFinset.mpr (ha i)
  · rw [heq,card_map]
    exact hE.2.1
  · intro v
    by_cases hv : ∃ i, l i = v
    · obtain ⟨i,rfl⟩ := hv
      rw [heq,mapped_filter,card_map]
      exact hE.2.2 i
    · have he : P.filter (fun e => v ∈ e) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨he,hve⟩ := mem_filter.mp he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        rcases Sym2.mem_iff.mp hve with h|h
        · exact hv ⟨i,h.symm⟩
        · exact hv ⟨_,h.symm⟩
      rw [he,card_empty]
      exact dvd_zero _

#print axioms cycle_piece
#print axioms DLP.Round11.route_refined_catalogue_edges_cut

set_option maxHeartbeats 2800000
theorem install_cut_catalogue {ρ h : ℝ} {N : ℕ} (hs : PieceSupply ρ h N)
    (C : Complex V) {d₁ d₂ : ℝ}
    (hn : N ≤ Fintype.card V) (hden : C.Dense d₁ d₂) (hd' : d₁ ≤ 1/4+h)
    (he : d₂ ≤ h) (hc : cutBound C ρ)
    (D : SimpleGraph V) [DecidableRel D.Adj] (G X : Finset (Sym2 V)) (W : Finset (Finset V))
    (hGX : Disjoint G X) (hX : X ⊆ D.edgeFinset) (hXC : X ⊆ C.graph.edgeFinset)
    (hG : ∀ e ∈ G, ¬e.IsDiag) (hW : ∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ G ∪ X)
    (d R M K B K' B' : ℕ) (hK : 0 < K) (hK' : 0 < K')
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).degree w ≤ R)
    (hM : ∀ e ∈ G ∪ X, (catalogueThrough W e).card ≤ M)
    (hcap : 3*G.card ≤ K*B) (hcap' : 2*size*W.card ≤ K'*B')
    (hspace : (B : ℝ)+12*M+2*(d+R+2*K)+4 < (1-2*d₁)*C.order)
    (hspace' : (B' : ℝ)+((d+R+2*K)+size*((d+R+2*K)*M+K')) ≤ h*C.order) :
    ∃ J : Finset (Sym2 V), ∃ catalogue : Finset (Finset V),
      Disjoint J D.edgeFinset ∧ J ⊆ C.graph.edgeFinset ∧
      (∀ w, (J.filter (fun e => w ∈ e)).card ≤ d+R+2*K+size*((d+R+2*K)*M+K')) ∧
      (∀ T ∈ catalogue, T.card = 3 ∧ triEdges T ⊆ J ∪ X) ∧
      (∀ e, (catalogueThrough catalogue e).card ≤ M + 2) ∧
      ∀ L ⊆ X, ∀ Q ⊆ W, Q.biUnion triEdges = G ∪ L →
        (↑Q : Set (Finset V)).PairwiseDisjoint triEdges →
        ∃ F ⊆ catalogue, IsDecomposition (TypedEncoding.host C)
          (TypedEncoding.types C) (J ∪ L) F := by
  obtain ⟨p,hp,hpaths,hconf,hquota⟩ := route_refined_catalogue_edges_cut C hden.degree D G W hG
    (fun T hT => (hW T hT).1) d R K B M hK hD hR (fun e he => hM e (mem_union_left _ he)) hcap hspace
  let routes := G.biUnion (fun e => (p e).edges)
  let used := Round14.protectEdges D routes
  let f (e : Sym2 V) := if e ∈ G then (p e).edges else {e}
  have hroutes : routes ⊆ C.graph.edgeFinset := by
    intro e he
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    exact (hp a ha).2.2.1 he
  have hroutesUsed : routes ⊆ used.edgeFinset := by
    intro e he
    rw [mem_edgeFinset,show used = D ⊔ fromEdgeSet (routes : Set (Sym2 V)) from rfl,
      edgeSet_sup,Set.mem_union,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet]
    exact Or.inr ⟨he,C.graph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hroutes he))⟩
  have hDused : D.edgeFinset ⊆ used.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (edgeSet_mono (le_sup_left : D ≤ used) (mem_edgeFinset.mp he))
  have hXused := hX.trans hDused
  have hf : (↑(G ∪ X) : Set (Sym2 V)).PairwiseDisjoint f :=
    physical_route_ownership G X p hpaths (fun e he => (hp e he).2.2.2.1.mono_right hX)
  have hused := protected_catalogue_routes_degree D G p d R K hD hG hR
    (fun e he => (hp e he).1) hquota
  have hcycle (T : Finset V) (hT : T ∈ W) := routed_catalogue_triangle C G W p T hT (hW T hT).1
    (fun e he hg => hXC ((mem_union.mp ((hW T hT).2 he)).resolve_left hg))
    (fun e he => ⟨(hp e he).1,(hp e he).2.1,(hp e he).2.2.1,(hp e he).2.2.2.2⟩) hconf
  have hex (T : Finset V) : ∃ a : Σ n : ℕ, Fin n ↪ V, T ∈ W →
      (a.1 = 3 ∨ a.1 = 6 ∨ a.1 = 9 ∨ a.1 = 12) ∧
      (∀ j, C.graph.Adj (a.2 j) (a.2 (finRotate a.1 j))) ∧
      univ.image (fun j => s(a.2 j,a.2 (finRotate a.1 j))) = (triEdges T).biUnion f := by
    by_cases hT : T ∈ W
    · obtain ⟨n,hn,l,hl,hb⟩ := hcycle T hT
      exact ⟨⟨n,l⟩,fun _ => ⟨hn,hl,hb⟩⟩
    · exact ⟨⟨0,⟨Fin.elim0,fun j => j.elim0⟩⟩,fun h => (hT h).elim⟩
  choose a ha using hex
  let n (T : Finset V) := (a T).1
  let l (T : Finset V) : Fin (n T) ↪ V := (a T).2
  let root (T : Finset V) := univ.image (l T)
  let P (T : Finset V) := univ.image (fun j => s(l T j,l T (finRotate (n T) j)))
  have hboundary (T : Finset V) (hT : T ∈ W) : P T = (triEdges T).biUnion f := (ha T hT).2.2
  have hP (T : Finset V) (hT : T ∈ W) : P T ⊆ used.edgeFinset := by
    rw [show P T = (triEdges T).biUnion f from hboundary T hT]
    intro e he
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
    by_cases h : a ∈ G
    · exact hroutesUsed (mem_biUnion.mpr ⟨a,h,by simpa only [f,ite_eq_left h] using he⟩)
    · have haX := (mem_union.mp ((hW T hT).2 ha)).resolve_left h
      have hea : e = a := by simpa [f,h] using he
      exact hea.symm ▸ hXused haX
  have hinc (T : Finset V) (_ : T ∈ W) (w : V) (hw : w ∈ root T) : ∃ e ∈ P T, w ∈ e := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact ⟨_,mem_image.mpr ⟨j,mem_univ _,rfl⟩,by simp⟩
  have href (e : Sym2 V) : (W.filter (fun T => e ∈ P T)).card ≤ M := by
    have heq : W.filter (fun T => e ∈ P T) = W.filter (fun T => e ∈ (triEdges T).biUnion f) :=
      filter_congr (fun T hT => by rw [hboundary T hT])
    rw [heq]
    exact expand_catalogue_refinement (G ∪ X) W triEdges f M (fun T hT => (hW T hT).2) hf hM e
  have hroot (w : V) : (W.filter (fun T => w ∈ root T)).card ≤ (d+R+2*K)*M := by
    refine (catalogue_vertex_root_bound W used.edgeFinset root P M w hP
      (fun T hT => hinc T hT w) (fun e _ => href e)).trans (Nat.mul_le_mul_right M ?_)
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]
    exact hused w

  have hroot' (w : V) : (W.filter (fun T => w ∈ support (P T))).card ≤ (d+R+2*K)*M := by
    refine (card_le_card ?_).trans (hroot w)
    intro T ht
    obtain ⟨ht,hw⟩ := mem_filter.mp ht
    obtain ⟨e,he,hw⟩ := (mem_filter.mp hw).2
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨ht,by
      rcases Sym2.mem_iff.mp hw with rfl | rfl <;> exact mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨J,hJ,hdis,haux⟩ := simultaneous hs C hn hden hd' he hc W P
    (fun T hT => cycle_piece (ha T hT).1 (l T) C.graph (ha T hT).2.1) used
    (d+R+2*K) ((d+R+2*K)*M) K' B' hK' hused hroot' hcap' (by push_cast; exact hspace')
  have hsep (T : Finset V) (hT : T ∈ W) (U : Finset V) (hU : U ∈ W) :
      Disjoint (J T) ((triEdges U).biUnion f) :=
    (hJ T hT).2.1.mono_right ((hboundary U hU) ▸ hP U hU)
  have hAbs (T : Finset V) (hT : T ∈ W) : IsAbsorber
      (TypedEncoding.host C) (TypedEncoding.types C)
      (J T) ((triEdges T).biUnion f) := (hboundary T hT) ▸ (hJ T hT).2.2
  obtain ⟨catalogue,hcatSupport,hcatRef,hcat⟩ := routed_catalogue_fixed_modes W triEdges f J hdis hsep hAbs
  refine ⟨W.biUnion J ∪ routes,catalogue,?_,?_,?_,?_,?_,?_⟩
  · apply disjoint_union_left.mpr
    constructor <;> apply Finset.disjoint_left.mpr <;> intro e he heD
    · obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
      exact Finset.disjoint_left.mp (hJ T hT).2.1 he (hDused heD)
    · obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
      exact Finset.disjoint_left.mp (hp a ha).2.2.2.1 he heD
  · apply union_subset _ hroutes
    intro e he
    obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
    obtain ⟨S,hS⟩ := (hAbs T hT).2.1
    obtain ⟨U,hU,heU⟩ := hS.exists_mem he
    have h := triEdges_subset_edges (hS.1 U hU) heU
    unfold TypedTriangle.edges at h
    exact mem_edgeFinset.mpr (mem_filter.mp h).2
  · intro w
    let D' := Round14.protectEdges used (W.biUnion J)
    have hsubset : W.biUnion J ∪ routes ⊆ D'.edgeFinset := by
      intro e he
      rw [mem_edgeFinset,show D' = used ⊔ fromEdgeSet (W.biUnion J : Set (Sym2 V)) from rfl,
        edgeSet_sup,Set.mem_union,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet]
      rcases mem_union.mp he with he | he
      · obtain ⟨T,hT,he'⟩ := mem_biUnion.mp he
        exact Or.inr ⟨he,Round14.absorber_edges_no_loops (hAbs T hT) e he'⟩
      · exact Or.inl (mem_edgeFinset.mp (hroutesUsed he))
    refine (card_le_card (filter_subset_filter _ hsubset)).trans ?_
    rw [← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree]

    exact haux w
  · intro T hT
    refine ⟨(hcatSupport T hT).1,?_⟩
    intro e he
    obtain ⟨U,hU,he⟩ := mem_biUnion.mp ((hcatSupport T hT).2 he)
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨U,hU,he⟩))
    · obtain ⟨a,ha,he⟩ := mem_biUnion.mp he
      by_cases h : a ∈ G
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨a,h,by simpa [f,h] using he⟩))
      · have haX := (mem_union.mp ((hW U hU).2 ha)).resolve_left h
        have hea : e = a := by simpa [f,h] using he
        exact mem_union_right _ (hea.symm ▸ haX)
  · intro e
    have hj : (W.filter (fun U => e ∈ J U)).card ≤ 1 := by
      rw [card_le_one]
      intro T hT U hU
      obtain ⟨hT,heT⟩ := mem_filter.mp hT
      obtain ⟨hU,heU⟩ := mem_filter.mp hU
      by_contra hne
      exact Finset.disjoint_left.mp (hdis hT hU hne) heT heU
    have hp := expand_catalogue_refinement (G ∪ X) W triEdges f M (fun T hT => (hW T hT).2) hf hM e
    unfold catalogueThrough
    exact (hcatRef e).trans (by omega)
  · intro L hL Q hQ hun hpart
    have hGL : G ∪ L ⊆ G ∪ X := by
      intro e he
      exact mem_union.mpr ((mem_union.mp he).imp id (fun h => hL h))
    have hfL : (↑(G ∪ L) : Set (Sym2 V)).PairwiseDisjoint f :=
      fun _ he _ he' hne => hf (hGL he) (hGL he') hne
    obtain ⟨F,hF,hmode'⟩ := hcat (G ∪ L) Q hQ hun hpart hfL
    refine ⟨F,hF,?_⟩
    rw [expanded_residual_edges G L p (hGX.mono_right hL),← union_assoc] at hmode'
    exact hmode'


def scaleK (M q : ℕ) := (2*size+3)*q*(M+1)*(1+M)
def scaleA (M q : ℕ) :=
  let k := scaleK M q
  1+M+2*k+size*((1+M+2*k)*M+k)
def scaleH (M q : ℕ) := 100+12*M+4*scaleA M q

private theorem pd_edge_count (D : SimpleGraph V) [DecidableRel D.Adj] (d : ℕ)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d) : 2*D.edgeFinset.card ≤ Fintype.card V*d := by
  calc
    _ = 2*(@SimpleGraph.edgeFinset V D D.fintypeEdgeSet).card :=
      congrArg (fun f : Fintype D.edgeSet => 2*(@SimpleGraph.edgeFinset V D f).card) (Subsingleton.elim _ _)
    _ = ∑ w : V, D.degree w := D.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _w : V, d := sum_le_sum (fun w _ => hD w)
    _ = _ := by simp

theorem route_sparse {ρ σ : ℝ} {N : ℕ} (hs : PieceSupply ρ σ N) (hσ₀ : σ ≤ 1/16)
    (C : Complex V) {d₁ d₂ : ℝ} (hn : N ≤ Fintype.card V)
    (hden : C.Dense d₁ d₂) (he₂ : d₂ ≤ σ) (hc : cutBound C ρ)
    (hN : 0 < C.order) (q : ℕ) (hq : 0 < q) (hr : d₁ ≤ 1/4+σ) (hσ : 2/(q : ℝ) ≤ σ)
    (D : SimpleGraph V) [DecidableRel D.Adj] (G X : Finset (Sym2 V)) (W : Finset (Finset V))
    (hGX : Disjoint G X) (hX : X ⊆ D.edgeFinset) (hXC : X ⊆ C.graph.edgeFinset)
    (hG : ∀ e ∈ G, ¬e.IsDiag) (hW : ∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ G ∪ X)
    (d R M : ℕ) (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (SimpleGraph.fromEdgeSet (G : Set (Sym2 V))).degree w ≤ R)
    (hM : ∀ e ∈ G ∪ X, (catalogueThrough W e).card ≤ M)
    (hrd : R = M*d) (hd0 : 1 ≤ d) (hsmall : ((scaleH M q*d : ℕ) : ℝ) ≤ σ*C.order) :
    ∃ J : Finset (Sym2 V), ∃ catalogue : Finset (Finset V),
      Disjoint J D.edgeFinset ∧ J ⊆ C.graph.edgeFinset ∧
      (∀ w, (J.filter (fun e => w ∈ e)).card ≤ scaleA M q*d) ∧
      (∀ T ∈ catalogue, T.card = 3 ∧ triEdges T ⊆ J ∪ X) ∧
      (∀ e, (catalogueThrough catalogue e).card ≤ M + 2) ∧
      ∀ L ⊆ X, ∀ Q ⊆ W, Q.biUnion triEdges = G ∪ L →
        (↑Q : Set (Finset V)).PairwiseDisjoint triEdges →
        ∃ F ⊆ catalogue, IsDecomposition (TypedEncoding.host C)
          (TypedEncoding.types C) (J ∪ L) F := by
  let n := Fintype.card V
  let K := scaleK M q*d
  let B := ⌈C.order/(q : ℝ)⌉₊
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hK : 0 < K := by unfold K scaleK; positivity
  have hB : n ≤ q*B := by
    have hh := (div_le_iff₀ hq').mp (show C.order/(q : ℝ) ≤ B from Nat.le_ceil _)
    rw [mul_comm] at hh
    unfold Complex.order at hh
    exact_mod_cast hh
  have hB' : (B : ℝ) < σ/2*C.order+1 := by
    have hc : (B : ℝ) < C.order/(q : ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    have hf := mul_le_mul_of_nonneg_right (show 1/(q : ℝ) ≤ σ/2 from by rw [div_le_div_iff₀ hq' (by norm_num : (0:ℝ)<2)]; linarith [(div_le_iff₀ hq').mp hσ]) hN.le
    rw [one_div,inv_mul_eq_div] at hf
    linarith
  have hGcard : 2*G.card ≤ n*R := by
    let G' := SimpleGraph.fromEdgeSet (G : Set (Sym2 V))
    have hGfin : @SimpleGraph.edgeFinset V G' G'.fintypeEdgeSet = G := by
      ext e
      change e ∈ @Set.toFinset (Sym2 V) G'.edgeSet G'.fintypeEdgeSet ↔ e ∈ G
      rw [@Set.mem_toFinset (Sym2 V) G'.edgeSet G'.fintypeEdgeSet e]
      change e ∈ (fromEdgeSet (G : Set (Sym2 V))).edgeSet ↔ e ∈ G
      rw [edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet]
      exact ⟨fun h => h.1,fun h => ⟨h,hG e h⟩⟩
    calc
      _ = 2*(@SimpleGraph.edgeFinset V G' G'.fintypeEdgeSet).card :=
        congrArg (fun E : Finset (Sym2 V) => 2*E.card) hGfin.symm
      _ = ∑ w : V, G'.degree w := G'.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _w : V, R := sum_le_sum (fun w _ => hR w)
      _ = _ := by simp [n]
  have hXcard : 2*X.card ≤ n*d :=
    (Nat.mul_le_mul_left 2 (card_le_card hX)).trans (pd_edge_count D d hD)
  have hWcard := catalogue_size_from_refinement (G ∪ X) W M hW hM

  have hcap₀ : (G.card+X.card) ≤ q*B*((1+M)*d) := by
    have hh : G.card+X.card ≤ n*(d+R) := by rw [mul_add]; omega
    rw [hrd] at hh
    rw [add_mul,one_mul]
    exact hh.trans (Nat.mul_le_mul_right _ hB)
  have hcap : 3*G.card ≤ K*B := by
    have hg : G.card ≤ q*B*((1+M)*d) := by omega
    have hh := Nat.mul_le_mul_left 3 hg
    apply hh.trans
    unfold K scaleK size cost
    nlinarith only [Nat.zero_le (q*B*((1+M)*d)),Nat.zero_le (q*B*((1+M)*d)*M)]
  have hcap' : 2*size*W.card ≤ K*B := by
    have hh := hWcard.trans (Nat.mul_le_mul_right M ((card_union_le G X).trans hcap₀))
    have hw : W.card ≤ q*B*((1+M)*d)*M := by omega
    apply (Nat.mul_le_mul_left (2*size) hw).trans
    unfold K scaleK size cost
    nlinarith only [Nat.zero_le (q*B*((1+M)*d)),Nat.zero_le (q*B*((1+M)*d)*M)]
  have he : d+R+2*K+size*((d+R+2*K)*M+K) = scaleA M q*d := by
    rw [hrd]
    dsimp only [K,scaleA]
    ring
  have he' : (d : ℝ)+R+2*K+(size : ℝ)*(((d : ℝ)+R+2*K)*M+K) = (scaleA M q : ℝ)*d := by
    exact_mod_cast he
  have hfit : 100+12*(M : ℝ)+4*((scaleA M q : ℝ)*d) ≤ σ*C.order := by
    unfold scaleH at hsmall
    push_cast at hsmall
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    nlinarith only [hsmall,hd',mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) M)]
  have hgap : 4*σ*C.order ≤ (1-2*d₁)*C.order :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  have hn₀ : 0 ≤ ((d : ℝ)+R+2*K)*M+K := by positivity
  have hn₁ : 0 ≤ (d : ℝ)+R+2*K := by positivity
  have hn₂ : 0 ≤ (M : ℝ) := by positivity
  obtain ⟨J,F,hDJ,hJ,hdeg,hF,href,hfinish⟩ :=
    install_cut_catalogue hs C hn hden hr he₂ hc D G X W hGX hX hXC hG hW
      d R M K B K B hK hK hD hR hM hcap hcap'
      (by linarith only [hB',hgap,hfit,he',hn₀,hn₁,hn₂,mul_nonneg (Nat.cast_nonneg (α := ℝ) size) hn₀])
      (by linarith only [hB',hfit,he',hn₀,hn₁,hn₂,mul_nonneg (Nat.cast_nonneg (α := ℝ) size) hn₀])
  rw [he] at hdeg

  exact ⟨J,F,hDJ,hJ,hdeg,hF,href,hfinish⟩

#print axioms route_sparse
open RefinedAbsorption RefinedAbsorption.Original2024 Filter
open scoped Topology

theorem cut_divisible {ρ σ : ℝ} {N : ℕ} (hs : PieceSupply ρ σ N) (hσ₀ : σ ≤ 1/16) (q : ℕ) (hq : 0 < q) (hσ : 2/(q : ℝ) ≤ σ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ}, 0 < C.order →
        N ≤ n → C.Dense d₁ d₂ → d₁ ≤ 1/4+σ → d₂ ≤ σ → cutBound C ρ →
        ∀ (P : SimpleGraph (Fin n)) [DecidableRel P.Adj]
          (X : Finset (Sym2 (Fin n))) (d R : ℕ) (Dx : ℝ),
          X ⊆ P.edgeFinset → X ⊆ C.graph.edgeFinset →
          (∀ v, (P.neighborFinset v).card ≤ d) →
          (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ Dx) →
          Dx ≤ (n : ℝ)/M → 1 ≤ ε*n → M*max Dx (budget n 2) ≤ (R : ℝ) →
          R = M*d → 1 ≤ d → ((scaleH M q*d : ℕ) : ℝ) ≤ σ*C.order →
          ∃ J : Finset (Sym2 (Fin n)), ∃ W : Finset (Finset (Fin n)),
            Disjoint J P.edgeFinset ∧ J ⊆ C.graph.edgeFinset ∧
            (∀ v, (J.filter (fun e => v ∈ e)).card ≤ scaleA M q*d) ∧
            (∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ J ∪ X) ∧
            (∀ e, (catalogueThrough W e).card ≤ M+2) ∧
            ∀ L ⊆ X, Div3 L →
              ∃ Q ⊆ W, TypedTriangle.IsDecomposition (TypedEncoding.host C)
                (TypedEncoding.types C) (J ∪ L) Q := by
  obtain ⟨M,hM,ε,hε,hOrd⟩ := ordinary_refined_catalogue_complete
  refine ⟨M,hM,ε,hε,?_⟩
  intro n C d₁ d₂ hn hn₀ hd hcoef hmiss hc P _ X d R Dx hXP hXC hP hX hDx hN hR hrd hd0 hsmall
  have hXnd (e : Sym2 (Fin n)) (he : e ∈ X) : ¬e.IsDiag :=
    C.graph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hXC he))
  obtain ⟨hXtop,hXdeg⟩ := refined_reserve_input X Dx hXnd hX
  obtain ⟨A,W,Q,hO,hRef,hA⟩ := hOrd n (X.image Sym2.toFinset) Dx hXtop hXdeg hDx hN
  obtain ⟨G,_,hGX,hG,hW,hRef,hGdeg,hSelect⟩ := refined_catalogue_physical X hXnd A W Q M hO hRef
  have hinst : instDecidableEqFin n = Classical.decEq (Fin n) := Subsingleton.elim _ _
  rw [hinst] at hW hRef
  have hGrad (v : Fin n) : (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))).degree v ≤ R := by
    have hEq : (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))).edgeFinset = G := by
      ext e
      rw [mem_edgeFinset,edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet]
      exact ⟨fun h => h.1,fun h => ⟨h,hG e h⟩⟩
    rw [← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter,hEq,hGdeg]
    have h := (hA {v} (by simp)).trans hR
    exact_mod_cast h
  have hGradAny (v : Fin n) (i : Fintype ((SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))).neighborSet v)) :
      @SimpleGraph.degree (Fin n) (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))) v i ≤ R := by
    convert hGrad v using 1
    exact congrArg
      (fun j : Fintype ((SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))).neighborSet v) =>
        @SimpleGraph.degree (Fin n) (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))) v j)
      (Subsingleton.elim _ _)
  have hdec : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a=b)) :=
    Subsingleton.elim _ _
  rw [hdec] at hd hc
  obtain ⟨J,W',hJP,hJC,hdegree,hW',hRef',hFinish⟩ := route_sparse hs hσ₀ C (by simpa using hn₀)
    hd hmiss hc hn q hq hcoef hσ
    P G X W hGX hXP hXC hG hW d R M hP (fun v => hGradAny v _) hRef hrd hd0 hsmall
  refine ⟨J,W',hJP,hJC,?_,?_,hRef',?_⟩
  · intro v
    convert hdegree v using 1
    apply congrArg Finset.card
    ext e
    simp only [mem_filter]
  · intro T hT
    refine ⟨(hW' T hT).1,?_⟩
    intro e he
    simpa only [mem_union] using (hW' T hT).2 he
  · intro L hL hPhys
    obtain ⟨hmass,hdegree⟩ := hPhys
    have hdegree' (v : Fin n) : 2 ∣ (L.filter (fun e => v ∈ e)).card := by
      convert hdegree v using 1
      apply congrArg Finset.card
      ext e
      simp only [mem_filter]
    obtain ⟨F,hF,hEq,hDis⟩ := hSelect L hL hmass hdegree'
    have h := by
      letI : DecidableEq (Fin n) := Classical.decEq _
      have hEq' : F.biUnion triEdges = G ∪ L := by
        ext e
        simpa only [mem_union,mem_biUnion] using Iff.of_eq (congrArg (fun S : Finset (Sym2 (Fin n)) => e ∈ S) hEq)
      exact hFinish L hL F hF hEq' hDis
    obtain ⟨D,hD,hdecomp⟩ := h
    refine ⟨D,hD,?_⟩
    convert hdecomp using 1
    ext e
    simp only [mem_union]


theorem install_cut {ρ σ : ℝ} {Nl : ℕ} (hs : PieceSupply ρ σ Nl)
    (hσ₀ : σ ≤ 1/16) (hσ : 0 < σ) : CutInstall ρ σ := by
  intro ζ hζ hζ₁
  obtain ⟨q,hq⟩ := exists_nat_ge (2/σ)
  have hq' : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq
  have hq₀ : 0 < q := by exact_mod_cast hq'
  have hqσ : 2/(q : ℝ) ≤ σ := (div_le_iff₀ hq').mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hσ).mp hq)
  obtain ⟨M,hM,ε,hε,hOrd⟩ := cut_divisible hs hσ₀ q hq₀ hqσ
  obtain ⟨_,_,Nb,hBud⟩ := eventually_power_ordinary_placement_budgets M 0 ε ζ hM hε hζ (by linarith)
  let g := 1+scaleA M q
  let c := g+scaleH M q+1
  have hc : 0 < (c : ℝ) := by dsimp [c]; positivity
  obtain ⟨Nf,hFit⟩ := eventually_atTop.mp (RefinedAbsorption.eventually_rpow_le_mul_rpow
    (show 1-ζ < (1 : ℝ) by linarith)
    (show 0 < min σ 1/(3*(c : ℝ)) by positivity)).natCast_atTop
  refine ⟨3*(c : ℝ),by positivity,max (max Nl Nb) (max Nf 1),?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ hreg hmiss hcut X hXC hXdeg
  have hnL : Nl ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnB : Nb ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnF : Nf ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₁ : 1 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  let U := (n : ℝ)^(1-ζ)
  let d := ⌈2*U⌉₊
  let a := g*d
  have hu : 1 ≤ U := Real.one_le_rpow hn' (by linarith)
  have hceil : 2*U ≤ (d : ℝ) := Nat.le_ceil _
  have hd0 : 1 ≤ d := by
    have h : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast h
  have hdU : (d : ℝ) ≤ 3*U := by
    have hh : (d : ℝ) < 2*U+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hOrdEq : C.order = (n : ℝ) := by simp [Complex.order]
  have hOrd₀ : 0 < C.order := by rw [hOrdEq]; linarith
  have hfit : (c : ℝ)*d ≤ min σ 1*n := by
    have hh := hFit n hnF
    rw [Real.rpow_one] at hh
    have h : U ≤ min σ 1*n/(3*(c : ℝ)) := by
      convert hh using 1
      ring
    have hx := (le_div_iff₀ (by positivity : 0 < 3*(c : ℝ))).mp h
    linarith only [hx,mul_le_mul_of_nonneg_left hdU hc.le]
  have hsmall : ((scaleH M q*d : ℕ) : ℝ) ≤ σ*C.order := by
    rw [hOrdEq]
    have hb : scaleH M q*d ≤ c*d := Nat.mul_le_mul_right d (by dsimp [c]; omega)
    refine (Nat.cast_le.mpr hb).trans ?_
    rw [Nat.cast_mul]
    exact hfit.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hLa : a ≤ c*d := by
    dsimp only [a]
    exact Nat.mul_le_mul_right d (by dsimp [c]; omega)
  obtain ⟨_,hεn,hDx,hB,_,_⟩ := hBud n hnB
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  let P := SimpleGraph.fromEdgeSet (X : Set (Sym2 (Fin n)))
  let : DecidableRel P.Adj := fun a b => Classical.propDecidable (P.Adj a b)
  have hLoop (Y : Finset (Sym2 (Fin n))) (hY : Y ⊆ C.graph.edgeFinset) (e) (he : e ∈ Y) :
      ¬e.IsDiag := C.graph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hY he))
  have hP (i : Fintype P.edgeSet) : @SimpleGraph.edgeFinset (Fin n) P i = X := by
    ext e
    rw [@SimpleGraph.mem_edgeFinset (Fin n) P e i]
    change e ∈ (SimpleGraph.fromEdgeSet (X : Set (Sym2 (Fin n)))).edgeSet ↔ _
    rw [edgeSet_fromEdgeSet,Set.mem_sdiff,Finset.mem_coe,Sym2.mem_diagSet]
    exact ⟨And.left,fun he => ⟨he,hLoop X hXC e he⟩⟩
  rw [hOrdEq] at hXdeg
  have hXD (v : Fin n) : (X.filter (fun e => v ∈ e)).card ≤ d := by
    have hh := (hXdeg v).trans hceil
    exact_mod_cast hh
  have hPdeg (v : Fin n) : (P.neighborFinset v).card ≤ d := by
    have hInc := protected_incidence_count P v
    rw [← hinst] at hInc
    rw [← hInc,hP]
    exact hXD v
  obtain ⟨O,W,hOP,hOC,hODeg,hW,hM',hSelect⟩ := hOrd n C hOrd₀ hnL hd hreg hmiss hcut
    P X d (M*d) (2*U) (by rw [hP]) hXC hPdeg hXdeg hDx hεn hB rfl hd0 hsmall

  rw [hP] at hOP
  refine ⟨O,?_,hOP.symm,?_,?_⟩
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,mem_edgeFinset.mp (hOC he)⟩
  · intro v
    rw [hOrdEq,filter_union]
    have hb : ((X.filter (fun e => v ∈ e) ∪ O.filter (fun e => v ∈ e)).card : ℝ) ≤ (c : ℝ)*d := by
      have hm : (X.filter (fun e => v ∈ e) ∪ O.filter (fun e => v ∈ e)).card ≤ a := by
        refine (card_union_le _ _).trans ((Nat.add_le_add (hXD v) (hODeg v)).trans_eq ?_)
        dsimp only [a,g]
        ring
      exact_mod_cast hm.trans hLa
    exact hb.trans ((mul_le_mul_of_nonneg_left hdU hc.le).trans_eq (by unfold U; ring))
  · intro R hR hdiv
    obtain ⟨F,_,hF⟩ := hSelect R hR hdiv
    exact ⟨F,hF⟩

#print axioms cut_divisible
#print axioms install_cut

theorem cut_installation :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∃ τ : ℝ, 0 < τ ∧ CutInstall γ τ := by
  refine ⟨1,one_pos,?_⟩
  intro γ hγ hγ'
  obtain ⟨h,hh,hs,N,hN⟩ := piece_supply hγ hγ'
  exact ⟨h,hh,install_cut hN (by linarith) hh⟩

open ComplexIncidence R10 Round8 Round16

/-- Candidate II. One common installation is chosen before the residual. -/
theorem enumeration_below_three_quarters :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ σ : ℝ, 0 < σ ∧ ∀ s : ℝ, 0 < s → s < 1/24 →
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ},
      N ≤ n → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → d₁ ≤ 1/4+σ → d₂ ≤ σ → cutBound C γ →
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
          |Real.log (exactDesigns C).card-(S-(2/3:ℝ)*m)| ≤ K*C.order^(2-s)) :=
  enumeration_from_install cut_installation

#print axioms cut_installation
#print axioms enumeration_below_three_quarters

end DLP.PaperD.Below
end
-- END CHECK
