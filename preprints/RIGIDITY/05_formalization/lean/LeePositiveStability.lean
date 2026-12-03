import LeeExtractionParameters

namespace DLP.PaperC

open Finset SimpleGraph DLP.S2GraphBridge SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

omit [Fintype V] in
private theorem card_filter_subtype (U : Finset V) (p : V → Prop) [DecidablePred p] :
    ((univ : Finset (↥U)).filter fun u => p u.val).card = (U.filter p).card := by
  let f : (↥U) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hm : ((univ : Finset (↥U)).filter fun u => p u.val).map f = U.filter p := by
    ext u
    constructor
    · intro hu
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
      exact mem_filter.mpr ⟨v.property,(mem_filter.mp hv).2⟩
    · intro hu
      obtain ⟨hu₀,hu₁⟩ := mem_filter.mp hu
      exact mem_map.mpr ⟨⟨u,hu₀⟩,mem_filter.mpr ⟨mem_univ _,hu₁⟩,rfl⟩
  rw [← hm,card_map]

private theorem card_with_exceptions (W S A B : Finset V)
    (h : ∀ u ∈ A, u ∈ W → u ∉ S → u ∈ B) :
    A.card ≤ B.card + ((univ : Finset V) \ W).card + S.card := by
  have hs : A ⊆ B ∪ (univ \ W) ∪ S := by
    intro u hu
    by_cases hw : u ∈ W
    · by_cases hs : u ∈ S
      · exact mem_union_right _ hs
      · exact mem_union_left _ (mem_union_left _ (h u hu hw hs))
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hw⟩))
  exact (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))

private theorem nat_surplus_le {a k : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : (a : ℝ) ≤ k + b) : (((a-k : ℕ) : ℝ)) ≤ b := by
  by_cases ha : k ≤ a
  · rw [Nat.cast_sub ha]
    linarith only [h]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge ha),Nat.cast_zero]
    exact hb

private abbrev StabilityRole := {s : Fin 3 × Fin 4 // s.1 = 0 ∨ s.2 ≠ 0}

private def stabilityOwner (s : StabilityRole) : Fin 4 := if s.val.1 = 1 then 0 else s.val.2

private def stabilityLabel {q : ℕ} (L : LeeBlockLabels V q) (s : StabilityRole) : V → Fin q :=
  if s.val.1 = 0 then L.internal else if s.val.1 = 1 then L.partner s.val.2 else L.positive

omit [Fintype V] in
private theorem card_at_most_of_representative (A : Finset V) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ u ∈ A, ∃ B : Finset V, A ⊆ B ∧ (B.card : ℝ) ≤ r) : (A.card : ℝ) ≤ r := by
  by_cases ha : A.Nonempty
  · obtain ⟨u,hu⟩ := ha
    obtain ⟨B,hB,hcard⟩ := h u hu
    exact (Nat.cast_le.mpr (card_le_card hB)).trans hcard
  · rw [not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
    exact hr

omit [Fintype V] in
set_option maxHeartbeats 1500000 in
/-- Every preliminary label cell on the trusted set is bounded by the
size of the corresponding extracted block. -/
private theorem preliminary_label_cell_le {c : V → Fin 4} {W : Finset V} {q : ℕ}
    (D : LeeExtractedPartitions c W q) (hq : 0 < q) (R : ℝ) (hR : 0 ≤ R)
    (hI : ∀ i, ∀ B ∈ D.internal i, B.Nonempty ∧ (B.card : ℝ) ≤ R)
    (hZ : ∀ i ≠ 0, ∀ B ∈ D.internal i, ((D.partnerCell i B).card : ℝ) ≤ R)
    (hT : ∀ i ≠ 0, ∀ j < q,
      (((W.filter fun v => c v = i).filter fun v => D.positive i v = some j).card : ℝ) ≤ R)
    (s : StabilityRole) (b : Fin q) :
    ((W.filter fun u => c u = stabilityOwner s ∧ stabilityLabel (D.preliminary hq) s u = b).card : ℝ) ≤ R := by
  let L := D.preliminary hq
  obtain ⟨⟨a,i⟩,hs⟩ := s
  fin_cases a
  · change ((W.filter fun u => c u = i ∧ L.internal u = b).card : ℝ) ≤ R
    apply card_at_most_of_representative _ _ hR
    intro u hu
    obtain ⟨huW,hcu,hlu⟩ := mem_filter.mp hu
    have hui : u ∈ W.filter fun x => c x = i := mem_filter.mpr ⟨huW,hcu⟩
    obtain ⟨B,hB,huB,_⟩ := (D.preliminary_internal_iff hq i u u hui hui).mp rfl
    refine ⟨B,?_,(hI i B hB).2⟩
    intro v hv
    obtain ⟨hvW,hcv,hlv⟩ := mem_filter.mp hv
    have hvi : v ∈ W.filter fun x => c x = i := mem_filter.mpr ⟨hvW,hcv⟩
    obtain ⟨A,hA,huA,hvA⟩ := (D.preliminary_internal_iff hq i u v hui hvi).mp (hlu.trans hlv.symm)
    have he : A = B := by
      by_contra hne
      exact Finset.disjoint_left.mp (D.internalDisjoint i hA hB hne) huA huB
    exact he ▸ hvA
  · have h₁ : (1 : Fin 3) ≠ 0 := by decide
    have hi : i ≠ 0 := hs.resolve_left h₁
    change ((W.filter fun u => c u = 0 ∧ L.partner i u = b).card : ℝ) ≤ R
    apply card_at_most_of_representative _ _ hR
    intro u hu
    obtain ⟨huW,hcu,hlu⟩ := mem_filter.mp hu
    have hu₀ : u ∈ W.filter fun x => c x = 0 := mem_filter.mpr ⟨huW,hcu⟩
    let B := D.partner i u
    have hB : B ∈ D.internal i := D.partnerValid i hi u hu₀
    obtain ⟨v,hv⟩ := (hI i B hB).1
    have hvi : v ∈ W.filter fun x => c x = i :=
      D.internalCover i ▸ mem_biUnion.mpr ⟨B,hB,hv⟩
    have hlabel := (D.preliminary_partner_iff hq i hi u v hu₀ hvi).mpr hv
    refine ⟨D.partnerCell i B,?_,hZ i hi B hB⟩
    intro x hx
    obtain ⟨hxW,hcx,hlx⟩ := mem_filter.mp hx
    have hx₀ : x ∈ W.filter fun u => c u = 0 := mem_filter.mpr ⟨hxW,hcx⟩
    have hB' := D.partnerValid i hi x hx₀
    have hv' := (D.preliminary_partner_iff hq i hi x v hx₀ hvi).mp ((hlx.trans hlu.symm).trans hlabel)
    have he : D.partner i x = B := by
      by_contra hne
      exact Finset.disjoint_left.mp (D.internalDisjoint i hB' hB hne) hv' hv
    exact mem_filter.mpr ⟨hxW,hcx,he⟩
  · have h₂ : (2 : Fin 3) ≠ 0 := by decide
    have hi : i ≠ 0 := hs.resolve_left h₂
    change ((W.filter fun u => c u = i ∧ L.positive u = b).card : ℝ) ≤ R
    apply card_at_most_of_representative _ _ hR
    intro u hu
    obtain ⟨huW,hcu,hlu⟩ := mem_filter.mp hu
    have hui : u ∈ W.filter fun x => c x = i := mem_filter.mpr ⟨huW,hcu⟩
    obtain ⟨j,hj,_⟩ := (D.preliminary_positive_iff hq i i hi hi u u hui hui).mp rfl
    have hj' := (D.positiveValid i hi).1 u hui j hj
    refine ⟨(W.filter fun v => c v = i).filter (fun v => D.positive i v = some j),?_,hT i hi j hj'⟩
    intro v hv
    obtain ⟨hvW,hcv,hlv⟩ := mem_filter.mp hv
    have hvi : v ∈ W.filter fun x => c x = i := mem_filter.mpr ⟨hvW,hcv⟩
    obtain ⟨k,hk,hv'⟩ := (D.preliminary_positive_iff hq i i hi hi u v hui hvi).mp (hlu.trans hlv.symm)
    have he : k = j := Option.some.inj (hk.symm.trans hj)
    exact mem_filter.mpr ⟨hvi,he ▸ hv'⟩

/-- Bound the reassignment cost after restricting to the rounded set.
The extra vertices in a cell come from restoring a discarded vertex
or recoloring its owner. -/
private theorem rebalance_on_rounded_set_le {q : ℕ} (L : LeeBlockLabels V q) (U W : Finset V)
    (c' : V → Fin 4) (k : ℕ) (R room : ℝ) (hroom : 0 ≤ room) (hR : R ≤ k+room)
    (hc : ∀ s : StabilityRole, ∀ b : Fin q,
      ((W.filter fun u => L.colour u = stabilityOwner s ∧ stabilityLabel L s u = b).card : ℝ) ≤ R) :
    let M := U.filter fun u => L.colour u ≠ c' u
    let p := (((univ : Finset V) \ W).card : ℝ)
    ((L.onVertices U).rebalanceCost (fun u => c' u.val) k : ℝ) ≤
      (M.card : ℝ) + 12*(q : ℝ)*(room+p+M.card) := by
  intro M p
  let loss := room+p+M.card
  have hLoss : 0 ≤ loss := by dsimp [loss,p]; positivity
  have hcount (s : StabilityRole) (b : Fin q) :
      (((((univ : Finset (↥U)).filter fun u =>
        c' u.val = stabilityOwner s ∧ stabilityLabel L s u.val = b).card - k : ℕ) : ℝ)) ≤ loss := by
    rw [card_filter_subtype U (fun v => c' v = stabilityOwner s ∧ stabilityLabel L s v = b)]
    apply nat_surplus_le hLoss
    have hsub := card_with_exceptions W M
      (U.filter fun u => c' u = stabilityOwner s ∧ stabilityLabel L s u = b)
      (W.filter fun u => L.colour u = stabilityOwner s ∧ stabilityLabel L s u = b)
      (by
        intro u hu hw hM
        obtain ⟨huU,huC,huB⟩ := mem_filter.mp hu
        have he : L.colour u = c' u :=
          Classical.not_not.mp (fun hh => hM (mem_filter.mpr ⟨huU,hh⟩))
        exact mem_filter.mpr ⟨hw,he.trans huC,huB⟩)
    have hsub' :
        ((U.filter fun u => c' u = stabilityOwner s ∧ stabilityLabel L s u = b).card : ℝ) ≤
        ((W.filter fun u => L.colour u = stabilityOwner s ∧ stabilityLabel L s u = b).card : ℝ)+p+M.card := by
      dsimp only [p]
      exact_mod_cast hsub
    dsimp only [loss]
    linarith only [hsub',hR,hc s b]
  have hroles : Fintype.card StabilityRole ≤ 12 := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_subtype_le (fun s : Fin 3 × Fin 4 => s.1 = 0 ∨ s.2 ≠ 0))
  have hroles' : (Fintype.card StabilityRole : ℝ) ≤ 12 := by exact_mod_cast hroles
  change ((↑(((univ : Finset (↥U)).filter fun u => L.colour u.val ≠ c' u.val).card +
    ∑ s : StabilityRole, ∑ b : Fin q,
      (((univ : Finset (↥U)).filter fun u =>
        c' u.val = stabilityOwner s ∧ stabilityLabel L s u.val = b).card - k)) : ℝ)) ≤ _
  rw [Nat.cast_add,card_filter_subtype U (fun v => L.colour v ≠ c' v),Nat.cast_sum]
  apply add_le_add_right
  simp only [Nat.cast_sum]
  calc
    _ ≤ ∑ _s : StabilityRole, ∑ _b : Fin q, loss := sum_le_sum fun s _ => sum_le_sum fun b _ => hcount s b
    _ = (Fintype.card StabilityRole : ℝ)*((q : ℝ)*loss) := by simp [nsmul_eq_mul]
    _ ≤ 12*((q : ℝ)*loss) := mul_le_mul_of_nonneg_right hroles' (by positivity)
    _ = _ := by dsimp only [loss]; ring

private theorem excluded_face_budget [LinearOrder V] (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0) (D M : ℕ)
    (hclass : ∀ i, 4*D+1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V-(C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M) :
    ((leeExtraForbiddenTriangles C c).card : ℝ) ≤
      (Fintype.card V : ℝ)^2*(2*(D : ℝ)+4*(M : ℝ)-Fintype.card V) := by
  have hb := physical_lee_triple_counts_le C c hface D M (Fintype.card V) hclass
    (fun _ => Fintype.card_subtype_le _) hD hM
  have hh : ((leeExtraForbiddenTriangles C c).card : ℚ) ≤
      (Fintype.card V : ℚ)^2*(2*(D : ℚ)+4*(M : ℚ)-Fintype.card V) := by
    linarith only [hb,Nat.cast_nonneg (α := ℚ) (leeBadOneEdgeTriples C c).card]
  exact_mod_cast hh

set_option maxHeartbeats 3400000 in
/-- The positive-slack stability endpoint, with constants uniform in
the finite ordered vertex type. All costs use the original order. -/
theorem lee_positive_slack_stability (η : ℝ) (hη : 0 < η) :
    ∃ (K δ : ℝ), 0 < K ∧ 0 < δ ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (C : Complex V) (c : V → Fin 4)
        (_hface : ∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0)
        (D M : ℕ) (_hclass : ∀ i, 4*D+1 < Fintype.card (ColourClass c i))
        (_hD : ∀ u, Fintype.card V-(C.nbrs u).card ≤ D)
        (_hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M),
        let n := Fintype.card V
        let s := 2*(D : ℝ)+4*(M : ℝ)-n
        0 < s → s ≤ δ*n → η*n ≤ D →
        ∃ (U : Finset V) (q r : ℕ) (L : LeeBlockLabels (↥U) q),
          let ε := Real.sqrt (s/n)
          0 < q ∧ 0 < r ∧ U.card = 4*q*r ∧ n-U.card < 4*q ∧
          L.Balanced r ∧ |(n : ℝ)/D-(q : ℝ)| ≤ K*ε ∧
          ((skeletonDifferences (complexOnVertices C U).graph L.graph).card : ℝ) ≤ K*ε*n^2 ∧
          ((faceDifferences (complexOnVertices C U) L.complex).card : ℝ) ≤ K*ε*n^3 := by
  obtain ⟨Q,δ,hQ,hδ,hextract⟩ := lee_aligned_extractions_from_slack η hη
  let j := leeBlockWidthCoeff Q
  let p := (Q : ℝ)*j+1215
  let a := leeExtractionEditCoeff Q
  let f := 4*(2360+(Q : ℝ))
  let b := f+12*(Q : ℝ)*(j+(p+Q)+1145+f)
  let K := 4*p/η+a+2*b+1
  have hj : 0 ≤ j := leeBlockWidthCoeff_nonneg Q
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have ha : 0 ≤ a := leeExtractionEditCoeff_nonneg Q
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hpη : 0 ≤ 4*p/η := div_nonneg (by positivity) hη.le
  refine ⟨K,δ,by dsimp [K]; linarith only [hpη,ha,hb],hδ,?_⟩
  intro V _ _ C c hface D M hclass hD hM n s hs hsδ hηD
  obtain ⟨ε,W,q,P,hε,hε1,hes,hq,hqQ,h4q,hdel,hsize,hI,hZ,hT,herr,he0⟩ :=
    hextract V C c hface D M hclass hD hM hs hsδ hηD
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs₁ : 1 ≤ s := by
    have hh : (n : ℝ) < 2*(D : ℝ)+4*(M : ℝ) := by dsimp [s] at hs; linarith only [hs]
    have hh' : n < 2*D+4*M := by dsimp [n] at hh ⊢; exact_mod_cast hh
    have hpos : (n : ℝ)+1 ≤ 2*(D : ℝ)+4*(M : ℝ) := by
      dsimp [n]
      exact_mod_cast Nat.succ_le_of_lt hh'
    dsimp [s]
    linarith only [hpos]
  have hεn : 1 ≤ ε*(n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε1 hε.le) hn'.le
    nlinarith only [hh,hes,hs₁]
  have hεeq : Real.sqrt (s/(n : ℝ)) = ε := by
    rw [(div_eq_iff hn'.ne').2 hes.symm,Real.sqrt_sq hε.le]
  obtain ⟨U,c',_,hUcard,_,hcounts,hchanges⟩ := lee_round_and_balance_colors (univ : Finset V) c q hq
    (by simpa only [card_univ] using h4q)
  let r' := n/(4*q)
  let N := U.card
  let S := U.filter fun u => c u ≠ c' u
  have hU : N = 4*q*r' := by simpa only [card_univ] using hUcard
  obtain ⟨hr',hpos,hN,_,hNU⟩ := lee_rounded_order n q hq h4q
  rw [← hU] at hN hNU hpos
  have hN' : (N : ℝ) ≤ n := by
    dsimp [N,n] at hN ⊢
    exact_mod_cast hN
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hdrop : (n : ℝ)-N ≤ 4*Q*(ε*n) := by
    have hl : n-N ≤ 4*Q := hNU.le.trans (Nat.mul_le_mul_left _ hqQ)
    have hh := mul_le_mul_of_nonneg_left hεn (show 0 ≤ 4*(Q : ℝ) by positivity)
    have hcast : ((n-N : ℕ) : ℝ) ≤ ((4*Q : ℕ) : ℝ) := Nat.cast_le.mpr hl
    rw [Nat.cast_sub hN] at hcast
    push_cast at hcast
    linarith only [hcast,hh]
  have htarget : (q : ℝ)*(r' : ℝ) = (N : ℝ)/4 := by
    have hh := congrArg (fun v : ℕ => (v : ℝ)) hU
    push_cast at hh
    linarith only [hh]
  have hdec : (fun a b : V => LinearOrder.toDecidableEq a b) =
      (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  have hdel' :
      ((@SDiff.sdiff (Finset V) (@Finset.instSDiff V (fun a b => Classical.propDecidable (a=b))) univ W).card : ℝ)
        ≤ 1145*ε*n := by
    rw [← hdec]
    exact hdel
  have hcolour (i : Fin 4) :
      ((U.filter fun u => c u = i).card : ℝ) ≤ (q : ℝ)*(r' : ℝ)+(2360+(Q : ℝ))*ε*n := by
    have hh := card_with_exceptions W ∅ (U.filter fun u => c u = i) (W.filter fun u => c u = i)
      (fun u hu hw _ => mem_filter.mpr ⟨hw,(mem_filter.mp hu).2⟩)
    rw [card_empty,add_zero] at hh
    have hh' : ((U.filter fun u => c u = i).card : ℝ) ≤
        ((W.filter fun u => c u = i).card : ℝ) +
        ((@SDiff.sdiff (Finset V) (@Finset.instSDiff V (fun a b => Classical.propDecidable (a=b))) univ W).card : ℝ) := by
      exact_mod_cast hh
    linarith only [hh',hdel',(abs_le.mp (hsize i)).2,htarget,hdrop]
  have hS : (S.card : ℝ) ≤ f*ε*n := by
    have hnew := hchanges
    simp only [card_univ] at hnew
    have hSame : (U.filter fun u => c' u ≠ c u) = S := by ext u; simp [S,eq_comm]
    rw [hSame] at hnew
    have hh : (S.card : ℝ) ≤ ∑ i : Fin 4, (((U.filter fun u => c u = i).card -
        q*r' : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hnew
    calc
      _ ≤ _ := hh
      _ ≤ ∑ _i : Fin 4, (2360+(Q : ℝ))*ε*n := by
        apply sum_le_sum
        intro i _
        apply nat_surplus_le (by positivity)
        push_cast
        exact hcolour i
      _ = _ := by simp [nsmul_eq_mul,f,mul_assoc]
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hradius : |(D : ℝ)/4-r'| ≤ (p+Q)*ε*n := by
    have hh : |(q : ℝ)*((D : ℝ)/4)-(n : ℝ)/4| ≤ p*ε*n := by
      dsimp only [p,j]
      linarith only [herr]
    have he : |(n : ℝ)/4-(q : ℝ)*(r' : ℝ)| ≤ (Q : ℝ)*ε*n := by
      rw [htarget,abs_of_nonneg (by linarith only [hN'])]
      linarith only [hdrop]
    have hw := (abs_sub_le ((q : ℝ)*((D : ℝ)/4)) ((n : ℝ)/4) ((q : ℝ)*r')).trans (add_le_add hh he)
    rw [← mul_sub,abs_mul,abs_of_pos hq'] at hw
    linarith only [hw,mul_le_mul_of_nonneg_right hq1 (abs_nonneg ((D : ℝ)/4-r'))]
  have hc' (i : Fin 4) : ((univ : Finset (↥U)).filter fun u => c' u.val = i).card = q*r' := by
    rw [card_filter_subtype U (fun v => c' v = i)]
    simpa only [card_univ] using hcounts i
  have hc0 : 0 ≤ (D : ℝ)/4 + j*(ε*n) := by positivity
  have hrole := preliminary_label_cell_le P hq ((D : ℝ)/4+j*(ε*n)) hc0
    (fun i B hB => ⟨(hI i B hB).1,by
      dsimp only [j]; linarith only [(abs_le.mp (hI i B hB).2).2]⟩)
    (fun i hi B hB => by dsimp only [j]; linarith only [(abs_le.mp (hZ i hi B hB).2).2])
    (fun i hi k hk => by dsimp only [j]; linarith only [(abs_le.mp (hT i hi k hk)).2])
  let room := (j+(p+Q))*ε*n
  have hroom : 0 ≤ room := by dsimp [room]; positivity
  have hroom' : (D : ℝ)/4+j*(ε*n) ≤ (r' : ℝ)+room := by
    dsimp only [room]
    linarith only [(abs_le.mp hradius).2]
  obtain ⟨L,_,hbal,hsk,hfa⟩ := lee_rounded_assembly_from_partitions P hq C U
    (fun u => c' u.val) r' hc' hface
  have hcost := rebalance_on_rounded_set_le (P.preliminary hq) U W c' r'
    ((D : ℝ)/4+j*(ε*n)) room hroom hroom' hrole
  let B := ((P.preliminary hq).onVertices U).rebalanceCost (fun u => c' u.val) r'
  have hB : (B : ℝ) ≤ b*ε*n := by
    have hQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    let X := @SDiff.sdiff (Finset V) (@Finset.instSDiff V (fun a b => Classical.propDecidable (a=b))) univ W
    change (B : ℝ) ≤ (S.card : ℝ)+12*(q : ℝ)*(room+(X.card : ℝ)+S.card) at hcost
    have hroom₁ : 0 ≤ room+(X.card : ℝ)+S.card := by positivity
    have hqcost := mul_le_mul_of_nonneg_right hQ' hroom₁
    have hsum :=
      mul_le_mul_of_nonneg_left (add_le_add (show (X.card : ℝ) ≤ _ from hdel') hS)
        (Nat.cast_nonneg (α := ℝ) Q)
    dsimp only [b,room]
    nlinarith only [hcost,hqcost,hsum,hS]
  have hFa := excluded_face_budget C c hface D M hclass hD hM
  have hF : ((leeExtraForbiddenTriangles C c).card : ℝ) ≤ ε*(n : ℝ)^3 := by
    change ((leeExtraForbiddenTriangles C c).card : ℝ) ≤ (n : ℝ)^2*s at hFa
    have hh := mul_le_mul_of_nonneg_right hε1 hε.le
    have hhh := mul_le_mul_of_nonneg_right hh (pow_nonneg hn'.le 3)
    have hs' := congrArg (fun x : ℝ => (n : ℝ)^2*x) hes
    nlinarith only [hFa,hs',hhh]
  have hsk' :
      ((skeletonDifferences (complexOnVertices C U).graph L.graph).card : ℝ) ≤
        (P.extractionEditBudget C.graph : ℝ)+(B : ℝ)*N := by
    dsimp only [B,N]
    exact_mod_cast hsk
  have hfa' :
      ((faceDifferences (complexOnVertices C U) L.complex).card : ℝ) ≤
        (B : ℝ)*(N : ℝ)^2+((P.extractionEditBudget C.graph : ℝ)+(B : ℝ)*N)*N+
          (leeExtraForbiddenTriangles C c).card := by
    dsimp only [B,N]
    exact_mod_cast hfa
  have hBpos : 0 ≤ (B : ℝ) := Nat.cast_nonneg _
  have hBN : (B : ℝ)*N ≤ b*ε*(n : ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hN' hBpos,mul_le_mul_of_nonneg_right hB hn'.le]
  have hBN2 : (B : ℝ)*(N : ℝ)^2 ≤ b*ε*(n : ℝ)^3 := by
    have hNN := pow_le_pow_left₀ hNNonneg hN' 2
    nlinarith only [mul_le_mul_of_nonneg_left hNN hBpos,mul_le_mul_of_nonneg_right hB (sq_nonneg (n : ℝ))]
  have hEn : (P.extractionEditBudget C.graph : ℝ)+(B : ℝ)*N ≤ (a+b)*ε*(n : ℝ)^2 := by
    nlinarith only [he0,hBN]
  have hEnpos : 0 ≤ (P.extractionEditBudget C.graph : ℝ)+(B : ℝ)*N := by positivity
  have hEn3 : ((P.extractionEditBudget C.graph : ℝ)+(B : ℝ)*N)*N ≤ (a+b)*ε*(n : ℝ)^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left hN' hEnpos,mul_le_mul_of_nonneg_right hEn hn'.le]
  have hqerr : |(n : ℝ)/(D : ℝ)-(q : ℝ)| ≤ (4*p/η)*ε := by
    have hDpos : (0 : ℝ) < D := (mul_pos hη hn').trans_le hηD
    have h₀ : |(n : ℝ)/(D : ℝ)-(q : ℝ)| * (D : ℝ) = |(n : ℝ)-(q : ℝ)*D| := by
      calc
        _ = |((n : ℝ)/D-(q : ℝ))*(D : ℝ)| := by rw [abs_mul,abs_of_pos hDpos]
        _ = _ := by rw [sub_mul,div_mul_cancel₀ _ hDpos.ne']
    have h₁ : |(n : ℝ)-(q : ℝ)*D| ≤ 4*p*ε*n := by
      rw [show (n : ℝ)-(q : ℝ)*D = -4*((q : ℝ)*((D : ℝ)/4)-(n : ℝ)/4) by ring,
        abs_mul,show |(-4 : ℝ)|=4 by norm_num]
      have hh : |(q : ℝ)*((D : ℝ)/4)-(n : ℝ)/4| ≤ p*ε*n := by
        dsimp only [p,j]
        linarith only [herr]
      linarith only [mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)]
    have hh : |(n : ℝ)/(D : ℝ)-(q : ℝ)| * (η*(n : ℝ)) ≤ 4*p*ε*n :=
      (mul_le_mul_of_nonneg_left hηD (abs_nonneg _)).trans (h₀.symm ▸ h₁)
    apply (le_of_mul_le_mul_right _ (mul_pos hη hn'))
    have hc : (4*p/η)*ε*(η*(n : ℝ)) = 4*p*ε*n := by field_simp
    rwa [hc]
  refine ⟨U,q,r',L,hq,hr',hU,hNU,hbal,?_,?_,?_⟩
  · rw [hεeq]
    exact hqerr.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith only [ha,hb]) hε.le)
  · rw [hεeq]
    have hgoal := mul_le_mul_of_nonneg_right
      (show a+b ≤ K by dsimp [K]; linarith only [hpη,hb]) (show 0 ≤ ε*(n : ℝ)^2 by positivity)
    nlinarith only [hsk',hEn,hgoal]
  · rw [hεeq]
    have hgoal := mul_le_mul_of_nonneg_right
      (show a+2*b+1 ≤ K by dsimp [K]; linarith only [hpη]) (show 0 ≤ ε*(n : ℝ)^3 by positivity)
    nlinarith only [hfa',hBN2,hEn3,hF,hgoal]

/-- With no rooted violations, a missing path closes whenever its
three colors have Lee sum zero. Loops count as missing pairs. -/
theorem lee_zero_rooted_missing_trans (C : Complex V) (c : V → Fin 4)
    (hzero : ∀ x, (rootedLeeViolations C c x).card = 0) (u v w : V)
    (hc : color (c u)+color (c v)+color (c w) = 0)
    (huv : ¬C.graph.Adj u v) (hvw : ¬C.graph.Adj v w) :
    ¬C.graph.Adj u w := by
  intro huw
  have huv' : u ≠ v := fun he => hvw (he ▸ huw)
  have hvw' : v ≠ w := fun he => huv (he.symm ▸ huw)
  let T : Finset V := {u,v,w}
  have hcard : T.card = 3 := by simp [T,huv',huw.ne,hvw']
  have hedge : presentTripleEdges C.graph T = {s(u,w)} := by
    ext e
    simp only [T,mem_presentTripleEdges,DLP.Trades.triEdges_triple huv' huw.ne hvw',
      mem_insert,mem_singleton,mem_edgeFinset]
    constructor
    · rintro ⟨rfl | rfl | rfl,ha⟩
      · exact (huv ha).elim
      · rfl
      · exact (hvw ha).elim
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl),huw⟩
  have hT : T ∈ rootedLeeViolations C c v := by
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hcard⟩,?_,?_⟩,by simp [T]⟩
    · simpa [T,sum_insert,huv',huw.ne,hvw',add_assoc] using hc
    · rw [hedge,card_singleton]
  exact (notMem_empty T ((card_eq_zero.mp (hzero v)) ▸ hT))

/-- At zero slack, every graph triangle with a nonzero Lee color sum
is an allowed face. -/
theorem lee_zero_slack_face_support [LinearOrder V] (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0) (D M : ℕ)
    (hclass : ∀ i, 4*D+1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V-(C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (hs : 2*(D : ℝ)+4*(M : ℝ)-(Fintype.card V : ℝ) = 0) :
    ∀ T : Finset V, T ∈ C.faces ↔ C.graph.IsNClique 3 T ∧ (∑ v ∈ T, color (c v)) ≠ 0 := by
  have hb := excluded_face_budget C c hface D M hclass hD hM
  rw [hs,mul_zero] at hb
  have he : leeExtraForbiddenTriangles C c = ∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast hb))
  intro T
  refine ⟨fun h => ⟨C.face_valid T h,hface T h⟩,?_⟩
  rintro ⟨hc,hn⟩
  by_contra ht
  let _ : DecidableEq V := fun a b => Classical.propDecidable (a=b)
  have hh : T ∈ leeExtraForbiddenTriangles C c :=
    mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr hc,ht,hn⟩
  exact notMem_empty T (he ▸ hh)

set_option maxHeartbeats 2400000 in
/-- The exact branch at zero slack when the missing degree is at
least sixteen. All vertices are retained. -/
theorem lee_zero_slack_stability_large_degree [LinearOrder V] (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0) (D M : ℕ)
    (hclass : ∀ i, 4*D+1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V-(C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (hs : 2*(D : ℝ)+4*(M : ℝ)-(Fintype.card V : ℝ) = 0) (hD16 : 16 ≤ D) :
    ∃ (q r : ℕ) (L : LeeBlockLabels (↥(univ : Finset V)) q),
      0 < q ∧ 0 < r ∧ Fintype.card V = 4*q*r ∧
      L.Balanced r ∧ (Fintype.card V : ℝ)/D = q ∧
      (skeletonDifferences (complexOnVertices C univ).graph L.graph).card = 0 ∧
      (faceDifferences (complexOnVertices C univ) L.complex).card = 0 := by
  let n := Fintype.card V
  have hcmax (i : Fin 4) : Fintype.card (ColourClass c i) ≤ n := Fintype.card_subtype_le _
  have hn₂ : 2 ≤ n := by
    have h := (hclass 0).trans_le (hcmax 0)
    omega
  have hn : 0 < n := by omega
  obtain ⟨hsize,hdeg,hviol⟩ := lee_zero_slack_extraction_inputs C c hface D M hclass hD hM hs
  obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.mp hn
  let r := leeMissingCount C c u 0
  have hr : (r : ℝ) = (D : ℝ)/4 := hdeg u 0
  have hr4 : 4 ≤ r := by
    have hh : (16 : ℝ) ≤ D := by exact_mod_cast hD16
    have hh' : (4 : ℝ) ≤ r := by linarith only [hh,hr]
    exact_mod_cast hh'
  have hclassCard (i : Fin 4) : ((univ.filter fun v => c v = i).card : ℝ) = (n : ℝ)/4 := by
    have he : (univ.filter fun v => c v = i).card = Fintype.card (ColourClass c i) :=
      (Fintype.card_of_subtype _ (fun v => by simp)).symm
    rw [he]
    exact hsize i
  have hprofile : ∀ v ∈ (univ : Finset V), ∀ i,
      |((retainedClosedMissing C c univ v i).card : ℝ)-(D : ℝ)/4| ≤ 1146*(0 : ℝ)*n := by
    intro v _ i
    change |(leeMissingCount C c v i : ℝ)-(D : ℝ)/4| ≤ _
    rw [hdeg v i,sub_self,abs_zero]
    positivity
  have hcap : LeeExtractionCaps C c (univ : Finset V) n 1 0 := by
    refine ⟨hn₂,by decide,by simp [n],by simp,?_,fun v _ => (hviol v).le,?_⟩
    · intro v _ i
      change 2*1 ≤ leeMissingCount C c v i
      have he : leeMissingCount C c v i = r := by exact_mod_cast (hdeg v i).trans hr.symm
      omega
    · intro i
      have h : (1 : ℝ) ≤ ((univ.filter fun v => c v = i).card : ℝ) := by
        have hh := (hclass i).trans_le (hcmax i)
        have hn4 : (4 : ℝ) ≤ n := by
          have hn4 : 4 ≤ n := by omega
          exact_mod_cast hn4
        linarith only [hclassCard i,hn4]
      exact_mod_cast h
  obtain ⟨q,P,hq,_,hI,hZ,hT,hqr,hbudget⟩ := hcap.aligned_partitions 0 ((D : ℝ)/4)
    (by norm_num) hn (by simpa only [Nat.cast_one,mul_one] using
      (show (4 : ℝ) ≤ (D : ℝ)/4 by rw [← hr]; exact_mod_cast hr4))
    (by simp) (by simp) hprofile (fun i => by rw [hclassCard i,sub_self,abs_zero]; positivity)
  have hqr' : (q : ℝ)*(r : ℝ) = (n : ℝ)/4 := by
    simp only [zero_mul,mul_zero,add_zero] at hqr
    rw [← hr] at hqr
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hqr (abs_nonneg _)))
  have hnqr : n = 4*q*r := by
    have he : (n : ℝ) = 4*(q : ℝ)*r := by linarith only [hqr']
    dsimp [n] at he ⊢
    exact_mod_cast he
  have hroles := preliminary_label_cell_le P hq (r : ℝ) (Nat.cast_nonneg _)
    (fun i B hB => ⟨(hI i B hB).1,by
      have hh := (hI i B hB).2
      simp only [zero_mul,mul_zero,← hr] at hh
      linarith only [(abs_le.mp hh).2]⟩)
    (fun i hi B hB => by
      have hh := (hZ i hi B hB).2
      simp only [zero_mul,mul_zero,← hr] at hh
      linarith only [(abs_le.mp hh).2])
    (fun i hi j hj => by
      have hh := hT i hi j hj
      simp only [zero_mul,mul_zero,← hr] at hh
      linarith only [(abs_le.mp hh).2])
  have hcost := rebalance_on_rounded_set_le (P.preliminary hq) univ univ c r (r : ℝ) 0
    le_rfl (by simp) hroles
  have hNoDelete :
      (@SDiff.sdiff (Finset V) (@Finset.instSDiff V (fun a b => Classical.propDecidable (a=b)))
        univ univ).card = 0 := by simp
  have hNoChanges : ((univ : Finset V).filter fun u => (P.preliminary hq).colour u ≠ c u).card = 0 := by
    simp [LeeExtractedPartitions.preliminary]
  have hb : ((P.preliminary hq).onVertices univ).rebalanceCost (fun v => c v.val) r = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hh : (((P.preliminary hq).onVertices univ).rebalanceCost (fun v => c v.val) r : ℝ) ≤ 0 := by
      simpa only [hNoDelete,hNoChanges,Nat.cast_zero,zero_add,add_zero,mul_zero] using hcost
    exact_mod_cast hh
  have he : P.extractionEditBudget C.graph = 0 := by
    simp only [zero_mul,mul_zero,hNoDelete,Nat.cast_zero,add_zero] at hbudget
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hbudget)
  have hf : (leeExtraForbiddenTriangles C c).card = 0 := by
    have hh := excluded_face_budget C c hface D M hclass hD hM
    rw [hs,mul_zero] at hh
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hh)
  have hcounts (i : Fin 4) :
      ((univ : Finset (↥(univ : Finset V))).filter fun v => c v.val = i).card = q*r := by
    rw [card_filter_subtype (univ : Finset V) (fun v => c v = i)]
    have hh : ((univ.filter fun v => c v = i).card : ℝ) = (q : ℝ)*r :=
      (hclassCard i).trans hqr'.symm
    exact_mod_cast hh
  obtain ⟨L,_,hbal,hsk,hfa⟩ :=
    lee_rounded_assembly_from_partitions P hq C univ (fun v => c v.val) r hcounts hface
  simp only [hb,he,hf,zero_mul,add_zero] at hsk hfa
  have hDn : (D : ℝ) = 4*(r : ℝ) := by linarith only [hr]
  have hdpos : (0 : ℝ) < D := by
    have h : (16 : ℝ) ≤ D := by exact_mod_cast hD16
    linarith only [h]
  have hqratio : (n : ℝ)/D = q := by
    apply (div_eq_iff hdpos.ne').2
    rw [hDn]
    linarith only [hqr']
  exact ⟨q,r,L,hq,by omega,hnqr,hbal,hqratio,Nat.eq_zero_of_le_zero hsk,Nat.eq_zero_of_le_zero hfa⟩

/-- The mixed stability conclusion for sufficiently large order,
including the exact branch of the boundary. -/
theorem lee_mixed_stability_large_order (η : ℝ) (hη : 0 < η) :
    ∃ (K δ : ℝ), 0 < K ∧ 0 < δ ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (C : Complex V) (c : V → Fin 4)
        (_hface : ∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0)
        (D M : ℕ) (_hclass : ∀ i, 4*D+1 < Fintype.card (ColourClass c i))
        (_hD : ∀ u, Fintype.card V-(C.nbrs u).card ≤ D)
        (_hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M),
        let n := Fintype.card V
        let s := 2*(D : ℝ)+4*(M : ℝ)-n
        16 ≤ η*n → η*n ≤ D → s ≤ δ*n →
        0 ≤ s ∧
        ∃ (U : Finset V) (q r : ℕ) (L : LeeBlockLabels (↥U) q),
          let ε := Real.sqrt (s/n)
          0 < q ∧ 0 < r ∧ U.card = 4*q*r ∧ n-U.card < 4*q ∧
          L.Balanced r ∧ |(n : ℝ)/D-(q : ℝ)| ≤ K*ε ∧
          ((skeletonDifferences (complexOnVertices C U).graph L.graph).card : ℝ) ≤ K*ε*n^2 ∧
          ((faceDifferences (complexOnVertices C U) L.complex).card : ℝ) ≤ K*ε*n^3 := by
  obtain ⟨K,δ,hK,hδ,hpos⟩ := lee_positive_slack_stability η hη
  refine ⟨K,δ,hK,hδ,?_⟩
  intro V _ _ C c hface D M hclass hD hM n s hlarge hηD hsδ
  have hM' (u v : V) (huv : C.graph.Adj u v) :
      (@Complex.missing V _ (fun a b => Classical.propDecidable (a=b)) C u v).card ≤ M := by
    have he : (fun a b : V => LinearOrder.toDecidableEq a b) =
        (fun a b => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
    exact he ▸ hM u v huv
  have hs : 0 ≤ s := (lee_simultaneous_degree_profile C c hface D M hclass hD hM').1
  refine ⟨hs,?_⟩
  by_cases hp : 0 < s
  · exact hpos V C c hface D M hclass hD hM hp hsδ hηD
  · have hs₀ : s = 0 := le_antisymm (le_of_not_gt hp) hs
    have hD16 : 16 ≤ D := by exact_mod_cast hlarge.trans hηD
    obtain ⟨q,r,L,hq,hr,hcard,hbal,hquot,hsk,hfa⟩ :=
      lee_zero_slack_stability_large_degree C c hface D M hclass hD hM hs₀ hD16
    refine ⟨univ,q,r,L,hq,hr,?_,?_,hbal,?_,?_,?_⟩
    · rw [card_univ,hcard]
    · simpa only [n,card_univ,Nat.sub_self] using Nat.mul_pos (by decide : 0 < 4) hq
    · simp [n,hquot,hs₀]
    · simp [hsk,hs₀]
    · simp [hfa,hs₀]

#print axioms preliminary_label_cell_le
#print axioms rebalance_on_rounded_set_le
#print axioms lee_positive_slack_stability
#print axioms lee_zero_rooted_missing_trans
#print axioms lee_zero_slack_face_support
#print axioms lee_zero_slack_stability_large_degree
#print axioms lee_mixed_stability_large_order

end
end DLP.PaperC
