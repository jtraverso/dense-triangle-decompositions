import Proof
import R11OrdinaryOmni
import R14RefinedPhysicalReserve
import R14PowerOrdinaryPlacementBudgets

/- Adapted from DLP R11 and R14. Keep the placement margin variable
   and pass the divisibility test directly to the ordinary selector. -/
set_option maxHeartbeats 3200000
noncomputable section
open Classical
namespace DLP.PaperD
open Finset SimpleGraph TypedTriangle Round11 Round14 RefinedAbsorption Filter
open scoped Topology


section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The last vertex avoids the fourth missing row in addition to the three
    rows paid by partner_row_card. -/
lemma last_row (C : Complex V) {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {a b c y z : V} (hbc : C.graph.Adj b c)
    (habz : C.Tri a b z) (hayc : C.Tri a y c) (hayz : C.Tri a y z) :
    (1-4*d₁-4*d₂)*C.order-5 ≤ (pairWitnesses C a b c y z).card := by
  have hbz := (C.tri_adj habz).2.2
  have hcy := (C.tri_adj hayc).2.2.symm
  have hyz := (C.tri_adj hayz).2.2
  let R := (C.link z b ∩ C.link c y ∩ C.link c b) \ {z,b,a,c,y}
  have hr : (1-4*d₁-3*d₂)*C.order-5 ≤ (R.card : ℝ) :=
    partner_row_card C hd hbz.symm hcy hbc.symm
  have hsub : R \ C.missing y z ⊆ pairWitnesses C a b c y z := by
    intro x hx
    obtain ⟨hrx,hm⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp hrx
    simp only [mem_inter,C.mem_link] at hl
    have ht : C.Tri y z x := by
      by_contra hf
      exact hm (Finset.mem_sdiff.mpr ⟨C.mem_common.mpr
        ⟨(C.tri_adj hl.1.2).2.2,(C.tri_adj hl.1.1).2.1⟩,mt C.mem_link.mp hf⟩)
    have rev (i j : V) (h : C.Tri i j x) : C.Tri x j i :=
      (C.tri_swap_right x i j).mp ((C.tri_swap_left i x j).mp ((C.tri_swap_right i j x).mp h))
    refine mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _,?_⟩,
      rev _ _ hl.1.1,rev _ _ hl.1.2,habz,hayc,rev _ _ hl.2,
      rev _ _ ((C.tri_swap_left y z x).mp ht)⟩
    simp only [mem_insert,mem_singleton] at hn ⊢
    tauto
  have hl : (((R \ C.missing y z).card : ℝ)) ≤ (pairWitnesses C a b c y z).card :=
    by exact_mod_cast card_le_card hsub
  linarith only [hr,hl,card_sdiff_lower R (C.missing y z),hd.missing y z hyz]

lemma permitted_pair (C : Complex V) {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (h₂ : 0 ≤ d₂) (hr : d₁+d₂ ≤ 1/4-σ)
    (D : SimpleGraph V) [DecidableRel D.Adj] (T S : Finset V) (d : ℕ)
    (hTg : T ∈ C.graph.cliqueFinset 3) (hD : ∀ v, (D.neighborFinset v).card ≤ d)
    (hs : (S.card : ℝ)+4*d+6 < 4*σ*C.order) :
    ∃ Q ∈ C.faces, ∃ J : Finset (Sym2 V), J.card = 6 ∧
      Disjoint J D.edgeFinset ∧ Disjoint (triEdges Q) D.edgeFinset ∧
      Disjoint (triEdges T) (triEdges Q) ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J (triEdges T ∪ triEdges Q) ∧
      (∀ v ∈ Q, v ∈ T ∨ v ∉ S) ∧ (∀ e ∈ J, ∀ v ∈ e, v ∈ T ∨ v ∉ S) := by
  have hT3 := (mem_cliqueFinset_iff.mp hTg).card_eq
  obtain ⟨a,b,c,_,_,_,hT⟩ := card_eq_three.mp hT3
  have ht := mem_cliqueFinset_iff.mp hTg
  rw [hT] at ht
  obtain ⟨hab,hac,hbc⟩ := SimpleGraph.is3Clique_triple_iff.mp ht
  let W := S ∪ T.biUnion (fun u => D.neighborFinset u)
  have hN : (T.biUnion (fun v => D.neighborFinset v)).card ≤ 3*d := calc
    _ ≤ ∑ v ∈ T, (D.neighborFinset v).card := card_biUnion_le
    _ ≤ ∑ _ ∈ T, d := sum_le_sum (fun v _ => hD v)
    _ = _ := by simp [hT3]
  have hW : (W.card : ℝ) ≤ S.card+3*(d : ℝ) := by
    exact_mod_cast (card_union_le S _).trans (Nat.add_le_add_left hN S.card)
  have hm : 4*σ*C.order ≤ (1-4*d₁-4*d₂)*C.order :=
    mul_le_mul_of_nonneg_right (by linarith) C.order_nonneg
  have hlink (u v : V) (huv : C.graph.Adj u v) :
      (1-2*d₁-d₂)*C.order ≤ (C.link u v).card := C.link_card_lower hd huv
  have hpos : (0 : ℝ) < ((C.link a c \ (W ∪ T)).card : ℝ) := by
    have hw : ((W ∪ T).card : ℝ) ≤ W.card+3 := by
      exact_mod_cast (card_union_le W T).trans (by rw [hT3])
    have hh : (1-4*d₁-4*d₂)*C.order ≤ (1-2*d₁-d₂)*C.order + (1-2*d₁-d₂)*C.order - C.order :=
      by linarith only [mul_nonneg h₂ C.order_nonneg]
    have hu : ((C.link a c).card : ℝ) ≤ C.order := by
      unfold Complex.order
      exact_mod_cast card_le_univ _
    linarith only [hlink a c hac,hu,hh,hm,hs,hW,hw,card_sdiff_lower (C.link a c) (W ∪ T),
      show (0 : ℝ) ≤ d by positivity]
  obtain ⟨y,hy₀⟩ := card_pos.mp (show 0 < (C.link a c \ (W ∪ T)).card by exact_mod_cast hpos)
  obtain ⟨hy,hyn⟩ := Finset.mem_sdiff.mp hy₀
  have hayc := (C.tri_swap_right a c y).mp (C.mem_link.mp hy)
  have hay := (C.tri_adj hayc).1
  let Z := W ∪ T ∪ D.neighborFinset y
  have hzcard : (Z.card : ℝ) ≤ W.card+3+d := by
    have hw := (card_union_le W T).trans (show W.card + T.card ≤ W.card + 3 by rw [hT3])
    exact_mod_cast (card_union_le (W ∪ T) (D.neighborFinset y)).trans (Nat.add_le_add hw (hD y))
  have hi : ((C.link a b).card : ℝ)+(C.link a y).card-C.order ≤
      (C.link a b ∩ C.link a y).card := card_inter_lower _ _
  have hzpos : (0 : ℝ) < (((C.link a b ∩ C.link a y) \ Z).card : ℝ) := by
    linarith only [hi,hlink a b hab,hlink a y hay,mul_nonneg h₂ C.order_nonneg,
      hW,hzcard,hm,hs,card_sdiff_lower (C.link a b ∩ C.link a y) Z]
  obtain ⟨z,hz₀⟩ := card_pos.mp
    (show 0 < ((C.link a b ∩ C.link a y) \ Z).card by exact_mod_cast hzpos)
  obtain ⟨hl,hzn⟩ := Finset.mem_sdiff.mp hz₀
  have habz := C.mem_link.mp (mem_inter.mp hl).1
  have hQ := C.mem_link.mp (mem_inter.mp hl).2
  have hy : y ∉ W := fun h => hyn (mem_union_left _ h)
  have hz : z ∉ W := fun h => hzn (mem_union_left _ (mem_union_left _ h))
  have he : s(y,z) ∉ D.edgeFinset := fun h =>
    hzn (mem_union_right _ ((D.mem_neighborFinset y z).mpr (mem_edgeFinset.mp h)))
  have hroots : [a,b,c,y,z].Nodup := by
    have hy' : y ∉ T := fun h => hyn (mem_union_right _ h)
    have hz' : z ∉ T := fun h => hzn (mem_union_left _ (mem_union_right _ h))
    rw [hT] at hy' hz'
    have hyz := (C.tri_ne hQ).2.2
    simp only [mem_insert,mem_singleton,not_or] at hy' hz'
    simp [hab.ne,hac.ne,hbc.ne,Ne.symm hy'.1,Ne.symm hy'.2.1,Ne.symm hy'.2.2,
      Ne.symm hz'.1,Ne.symm hz'.2.1,Ne.symm hz'.2.2,hyz]
  have hbudget' : S.card+4*d < (pairWitnesses C a b c y z).card := by
    have hh := last_row C hd hbc habz hayc hQ
    have hf : (S.card : ℝ)+4*d < (pairWitnesses C a b c y z).card := by linarith
    exact_mod_cast hf
  have havoid {u v : V} (hu : u ∈ T) (hv : v ∉ W) : ¬D.Adj u v := by
    intro hadj
    exact hv (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,(D.mem_neighborFinset u v).mpr hadj⟩))
  obtain ⟨x,_,hxS,hcard,hJD,habs⟩ := pair_gadget_avoiding_explicit C D S hD hbudget' hroots
    (havoid (by simp [hT]) hz) (havoid (by simp [hT]) hy)
  let J := pairPrivateEdges b c x y z
  have hrootfacts : a ≠ y ∧ a ≠ z ∧ y ≠ z ∧ b ≠ y ∧ b ≠ z ∧ c ≠ y ∧ c ≠ z := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true] at hroots
    tauto
  obtain ⟨hay,haz,hyz,hby,hbz,hcy,hcz⟩ := hrootfacts
  have hQD : Disjoint (triEdges ({a,y,z} : Finset V)) D.edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e hp heD
    have ha : a ∈ T := by simp [hT]
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu,hv,hn⟩ := mem_triEdges.mp hp
      have hadj : D.Adj u v := mem_edgeFinset.mp heD
      have hnoay : ¬D.Adj a y := havoid ha hy
      have hnoaz : ¬D.Adj a z := havoid ha hz
      have hno : ¬D.Adj y z := fun h => he (mem_edgeFinset.mpr h)
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals first
        | exact hadj.ne rfl
        | exact hnoay hadj
        | exact hnoay hadj.symm
        | exact hnoaz hadj
        | exact hnoaz hadj.symm
        | exact hno hadj
        | exact hno hadj.symm
  refine ⟨{a,y,z},hQ,J,hcard,hJD,hQD,?_,?_,?_,?_⟩
  · rw [hT]
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu,hv,hn⟩ := mem_triEdges.mp h₁
      obtain ⟨hu',hv',_⟩ := mem_triEdges.mp h₂
      simp only [mem_insert,mem_singleton] at hu hv hu' hv'
      have hua : u = a := by
        rcases hu' with h | rfl | rfl
        · exact h
        · simp [hay.symm,hby.symm,hcy.symm] at hu
        · simp [haz.symm,hbz.symm,hcz.symm] at hu
      have hva : v = a := by
        rcases hv' with h | rfl | rfl
        · exact h
        · simp [hay.symm,hby.symm,hcy.symm] at hv
        · simp [haz.symm,hbz.symm,hcz.symm] at hv
      exact hn (hua.trans hva.symm)
  · simpa only [hT] using habs
  · intro v hv
    have hyS : y ∉ S := fun h => hy (mem_union_left _ h)
    have hzS : z ∉ S := fun h => hz (mem_union_left _ h)
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl (by simp [hT])
    · exact Or.inr hyS
    · exact Or.inr hzS
  · intro e he v hv
    have hyS : y ∉ S := fun h => hy (mem_union_left _ h)
    have hzS : z ∉ S := fun h => hz (mem_union_left _ h)
    simp only [J,pairPrivateEdges,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [Sym2.mem_iff] at hv <;> rcases hv with rfl | rfl <;>
      first | exact Or.inr hxS | exact Or.inr hyS | exact Or.inr hzS |
        exact Or.inl (by simp [hT])


lemma permitted_single (C : Complex V) {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (h₂ : 0 ≤ d₂) (hr : d₁+d₂ ≤ 1/4-σ)
    (T : Finset V) (hT : T ∈ C.graph.cliqueFinset 3)
    (D : SimpleGraph V) [DecidableRel D.Adj] (S : Finset V) (d : ℕ)
    (hD : ∀ v, (D.neighborFinset v).card ≤ d)
    (hs : (S.card : ℝ)+4*d+6 < 4*σ*C.order) :
    ∃ A : Finset (Sym2 V), A.card ≤ 36 ∧ Disjoint A D.edgeFinset ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) A (triEdges T) ∧
      (∀ e ∈ A, ∀ v ∈ e, v ∈ T ∨ v ∉ S) := by
  obtain ⟨Q,hQ,J,hJcard,hJD,hQD,hTQ,hJ,hQv,hJv⟩ :=
    permitted_pair C hd h₂ hr D T S d hT hD hs
  have hA : IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) ∅ (triEdges Q) := by
    refine ⟨by simp,⟨∅,?_⟩,⟨{Q},?_⟩⟩
    · exact ⟨by simp,by simp,by simp⟩
    · simp only [empty_union]
      refine ⟨?_,?_,by simp⟩
      · intro R hR
        obtain rfl := mem_singleton.mp hR
        exact (TypedEncoding.isAllowed_iff C _).mpr hQ
      · intro R hR R' hR' hne
        exact (hne ((mem_singleton.mp hR).trans (mem_singleton.mp hR').symm)).elim
  have hQedges := card_triEdges_three (C.face_valid Q hQ).card_eq
  let unionC (K L : Finset (Sym2 V)) : Finset (Sym2 V) :=
    letI : DecidableEq V := Classical.decEq V
    K ∪ L
  have hUnion (K L : Finset (Sym2 V)) : unionC K L = K ∪ L := by
    ext e
    simp only [unionC,mem_union]
  have hJc : IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J
      (unionC (triEdges T) (triEdges Q)) := by
    rw [hUnion]
    exact hJ
  obtain ⟨habs,hcard⟩ := absorb_pair_via_partner hJc hA (by simp) (by simp) hTQ
  change IsAbsorber _ _ (unionC J (unionC ∅ (triEdges Q))) (triEdges T) at habs
  change (unionC J (unionC ∅ (triEdges Q))).card = J.card+ (∅ : Finset (Sym2 V)).card+(triEdges Q).card at hcard
  simp only [hUnion] at habs hcard
  simp only [empty_union,card_empty] at habs hcard
  refine ⟨J ∪ triEdges Q,by omega,disjoint_union_left.mpr ⟨hJD,hQD⟩,habs,?_⟩
  intro e he v hv
  rcases mem_union.mp he with he | he
  · exact hJv e he v hv
  · apply hQv v
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha,hb,_⟩ := mem_triEdges.mp he
      exact (Sym2.mem_iff.mp hv).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
end

section
variable {V : Type} [Fintype V]
theorem place_permitted (C : Complex V) {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (h₂ : 0 ≤ d₂) (hr : d₁+d₂ ≤ 1/4-σ)
    (W : Finset (Finset V)) (hW : W ⊆ C.graph.cliqueFinset 3)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d R K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (W.filter (fun T => w ∈ T)).card ≤ R)
    (hcap : 72*W.card ≤ K*B) (hsmall : (B : ℝ)+4*(d+36*(R+K))+6 < 4*σ*C.order) :
    ∃ J : Finset V → Finset (Sym2 V),
      (∀ T ∈ W, (J T).card ≤ 36 ∧ Disjoint (J T) D.edgeFinset ∧
        IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (J T) (triEdges T)) ∧
      (W : Set (Finset V)).PairwiseDisjoint J ∧
      ∀ w, ((protectEdges D (W.biUnion J)).neighborFinset w).card ≤ d+36*(R+K) := by
  refine place_bounded_piece_family W id (fun T J => IsAbsorber
    (TypedEncoding.host C) (TypedEncoding.types C) J (triEdges T)) D d R K B 36 hK hD hR hcap ?_
  intro T hT used _ S hdeg hS
  have hs : (S.card : ℝ)+4*((d+36*(R+K) : ℕ) : ℝ)+6 < 4*σ*C.order := by
    have hc : (S.card : ℝ) ≤ B := by exact_mod_cast hS
    push_cast
    linarith
  obtain ⟨J,hJ,hsep,habs,hv⟩ := permitted_single C hd h₂ hr T (hW hT) used S _ hdeg hs
  exact ⟨J,hJ,hsep,habs,absorber_edges_no_loops habs,hv⟩

theorem install_permitted {V : Type} [Fintype V] (C : Complex V)
    {d₁ d₂ σ : ℝ} (hd : C.Dense d₁ d₂)
    (h₂ : 0 ≤ d₂) (hr : d₁+d₂ ≤ 1/4-σ) (W : Finset (Finset V)) (hW : W ⊆ C.graph.cliqueFinset 3)
    (X O : Finset (Sym2 V)) (hOX : Disjoint O X)
    (hselect : ∀ R ⊆ X, Div3 R →
      ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
        (TypedEncoding.types (ordinaryComplex C)) (O ∪ R) Q)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d R K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hXD : X ⊆ D.edgeFinset) (hOD : O ⊆ D.edgeFinset) (hWD : W.biUnion triEdges ⊆ D.edgeFinset)
    (hR : ∀ w, (W.filter (fun T => w ∈ T)).card ≤ R)
    (hcap : 72*W.card ≤ K*B) (hsmall : (B : ℝ)+4*(d+36*(R+K))+6 < 4*σ*C.order) :
    ∃ A : Finset (Sym2 V), Disjoint A X ∧ A ⊆ edges (TypedEncoding.host C) ∧
      (∀ w, ((X ∪ A).filter (fun e => w ∈ e)).card ≤ d+36*(R+K)) ∧
      ∀ R ⊆ X, Div3 R →
        ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F := by
  obtain ⟨S,hS,hSdis,hSdeg⟩ := place_permitted C hd h₂ hr W hW D d R K B hK hD hR hcap hsmall
  let Ps := W.biUnion S
  let A := O ∪ Ps
  have hsep (T : Finset V) (hT : T ∈ W) (U : Finset V) (hU : U ∈ W) :
      Disjoint (S T) ((triEdges U).biUnion (fun e => {e})) := by
    rw [biUnion_singleton_eq_self]
    exact (hS T hT).2.1.mono_right (fun e he => hWD (mem_biUnion.mpr ⟨U,hU,he⟩))
  have hAbs (T : Finset V) (hT : T ∈ W) :
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (S T)
        ((triEdges T).biUnion (fun e => {e})) := by
    rw [biUnion_singleton_eq_self]
    exact (hS T hT).2.2
  obtain ⟨_,_,_,hModes⟩ := routed_catalogue_fixed_modes W triEdges (fun e => {e}) S hSdis hsep hAbs
  have hsMode (P : Finset (Sym2 V)) :
      (P : Set (Sym2 V)).PairwiseDisjoint (fun e => ({e} : Finset (Sym2 V))) := by
    intro e _ f _ hef
    simpa using hef
  have hmode : ∀ L ⊆ X, Div3 L →
      ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ L) F := by
    intro L hL hLc
    obtain ⟨Q,hQ,hQm⟩ := hselect L hL hLc
    obtain ⟨F,_,hF⟩ := hModes (O ∪ L) Q hQ hQm.2.2 hQm.2.1 (hsMode _)
    rw [biUnion_singleton_eq_self] at hF
    exact ⟨F,by simpa only [A,Ps,union_assoc,union_left_comm,union_comm] using hF⟩
  have hPsAvoid : Disjoint Ps D.edgeFinset :=
    (disjoint_biUnion_left _ _ _).mpr (fun T hT => (hS T hT).2.1)
  have hPsLoop (e : Sym2 V) (he : e ∈ Ps) : ¬e.IsDiag := by
    obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
    exact absorber_edges_no_loops (hS T hT).2.2 e he
  refine ⟨A,disjoint_union_left.mpr ⟨hOX,hPsAvoid.mono_right hXD⟩,?_,?_,hmode⟩
  · obtain ⟨F,hF⟩ := hmode ∅ (empty_subset _) div_empty
    intro e he
    obtain ⟨T,hT,heT⟩ := hF.exists_mem (mem_union_left _ he)
    exact triEdges_subset_edges (hF.1 T hT) heT
  · intro w
    have hsub : X ∪ A ⊆ (protectEdges D Ps).edgeFinset := by
      intro e he
      rw [protectEdges_edgeFinset_eq D Ps hPsLoop]
      have he' : e ∈ D.edgeSet ∨ e ∈ Ps := by
        simp only [A,mem_union] at he
        rcases he with he | he | he
        · exact Or.inl (mem_edgeFinset.mp (hXD he))
        · exact Or.inl (mem_edgeFinset.mp (hOD he))
        · exact Or.inr he
      rcases he' with he' | he'
      · apply mem_union_left
        let : DecidableRel D.Adj := fun a b => Classical.propDecidable (D.Adj a b)
        exact mem_edgeFinset.mpr he'
      · exact mem_union_right _ he'
    exact (card_le_card (filter_subset_filter _ hsub)).trans
      ((protected_incidence_count (protectEdges D Ps) w).le.trans (hSdeg w))

end


open RefinedAbsorption.Original2024

def scaleK (M q : ℕ) := 45*q*(M+1)*(1+M)
def scaleA (M q : ℕ) :=
  let k := scaleK M q
  1+M+2*k+144*((1+M+2*k)*M+k)
def scaleH (M q : ℕ) := 100+12*M+4*scaleA M q

section
variable {V : Type} [Fintype V]
private theorem pd_edge_count (D : SimpleGraph V) [DecidableRel D.Adj] (d : ℕ)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d) : 2*D.edgeFinset.card ≤ Fintype.card V*d := by
  calc
    _ = 2*(@SimpleGraph.edgeFinset V D D.fintypeEdgeSet).card :=
      congrArg (fun f : Fintype D.edgeSet => 2*(@SimpleGraph.edgeFinset V D f).card) (Subsingleton.elim _ _)
    _ = ∑ w : V, D.degree w := D.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _w : V, d := sum_le_sum (fun w _ => hD w)
    _ = _ := by simp

theorem route_sparse (C : Complex V) {d₁ : ℝ}
    (hN : 0 < C.order) (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u) (q : ℕ) (hq : 0 < q) {σ : ℝ} (hr : d₁ ≤ 1/4-σ) (hσ : 1/(q : ℝ) ≤ σ)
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
        ∃ F ⊆ catalogue, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
          (TypedEncoding.types (ordinaryComplex C)) (J ∪ L) F := by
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
  have hB' : (B : ℝ) < σ*C.order+1 := by
    have hc : (B : ℝ) < C.order/(q : ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    have hf := mul_le_mul_of_nonneg_right hσ hN.le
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
    unfold K scaleK
    nlinarith only [Nat.zero_le (q*B*((1+M)*d)),Nat.zero_le (q*B*((1+M)*d)*M)]
  have hcap' : 45*W.card ≤ K*B := by
    have hh := hWcard.trans (Nat.mul_le_mul_right M ((card_union_le G X).trans hcap₀))
    have hw : W.card ≤ q*B*((1+M)*d)*M := by omega
    apply (Nat.mul_le_mul_left 45 hw).trans
    unfold K scaleK
    nlinarith only [Nat.zero_le (q*B*((1+M)*d))]
  have he : d+R+2*K+144*((d+R+2*K)*M+K) = scaleA M q*d := by
    rw [hrd]
    dsimp only [K,scaleA]
    ring
  have he' : (d : ℝ)+R+2*K+144*(((d : ℝ)+R+2*K)*M+K) = (scaleA M q : ℝ)*d := by
    exact_mod_cast he
  have hfit : 100+12*(M : ℝ)+4*((scaleA M q : ℝ)*d) ≤ σ*C.order := by
    unfold scaleH at hsmall
    push_cast at hsmall
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    nlinarith only [hsmall,hd',mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) M)]
  have hgap : 4*σ*C.order ≤ (1-4*d₁)*C.order :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  have hn₀ : 0 ≤ ((d : ℝ)+R+2*K)*M+K := by positivity
  have hn₁ : 0 ≤ (d : ℝ)+R+2*K := by positivity
  have hn₂ : 0 ≤ (M : ℝ) := by positivity
  obtain ⟨J,F,hDJ,hJ,hdeg,hF,href,hfinish⟩ :=
    install_ordinary_refined_catalogue C hN hd D G X W hGX hX hXC hG hW
      d R M K B K B hK hK hD hR hM hcap hcap'
      (by linarith only [hB',hgap,hfit,he',hn₀,hn₁,hn₂])
      (by linarith only [hB',hgap,hfit,he',hn₀,hn₁,hn₂])
  rw [he] at hdeg
  exact ⟨J,F,hDJ,hJ,hdeg,hF,href,hfinish⟩
end

theorem ordinary_divisible (q : ℕ) (hq : 0 < q) {σ : ℝ} (hσ : 1/(q : ℝ) ≤ σ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ : ℝ}, 0 < C.order →
        (∀ v, (1-d₁)*C.order ≤ C.degree v) → d₁ ≤ 1/4-σ →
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
              ∃ Q ⊆ W, TypedTriangle.IsDecomposition (TypedEncoding.host (ordinaryComplex C))
                (TypedEncoding.types (ordinaryComplex C)) (J ∪ L) Q := by
  obtain ⟨M,hM,ε,hε,hOrd⟩ := ordinary_refined_catalogue_complete
  refine ⟨M,hM,ε,hε,?_⟩
  intro n C d₁ hn hd hcoef P _ X d R Dx hXP hXC hP hX hDx hN hR hrd hd0 hsmall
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
  obtain ⟨J,W',hJP,hJC,hdegree,hW',hRef',hFinish⟩ := route_sparse C hn hd q hq hcoef hσ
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


/-- Arbitrarily small placement margins, with the same selector for all residuals. -/
theorem transfer (M q : ℕ) (hq : 0 < q) {σ : ℝ} (hσ : 2/(q : ℝ) ≤ σ) :
    ∃ L N : ℕ, 0 < L ∧
      ∀ {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ},
        N ≤ Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₂ → d₁+d₂ ≤ 1/4-σ →
        ∀ (D : SimpleGraph V) [DecidableRel D.Adj] (d : ℕ) (W : Finset (Finset V)) (X O : Finset (Sym2 V)),
          1 ≤ d → L*d ≤ Fintype.card V → (∀ w, (D.neighborFinset w).card ≤ d) →
          X ⊆ D.edgeFinset → O ⊆ D.edgeFinset → Disjoint O X →
          (∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ O ∪ X) → O ∪ X ⊆ C.graph.edgeFinset →
          (∀ e, (catalogueThrough W e).card ≤ M) →
          (∀ S ⊆ X, Div3 S →
              ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
                (TypedEncoding.types (ordinaryComplex C)) (O ∪ S) Q) →
          ∃ A : Finset (Sym2 V), Disjoint A X ∧ A ⊆ edges (TypedEncoding.host C) ∧
            (∀ w, ((X ∪ A).filter (fun e => w ∈ e)).card ≤ L*d) ∧
            ∀ S ⊆ X, Div3 S →
              ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ S) F := by
  obtain ⟨L,N,hL,hcap⟩ := catalogue_cap_parameters M q hq
  refine ⟨L,N,hL,?_⟩
  intro V _ C d₁ d₂ hn hd h₂ hreg D _ d W X O hd₀ hdL hD hXD hOD hOX hW hEdges hM hSel
  have hT (T : Finset V) (hT : T ∈ W) : T ∈ C.graph.cliqueFinset 3 := by
    apply mem_cliqueFinset_iff.mpr
    refine ⟨?_,(hW T hT).1⟩
    intro a ha b hb hab
    exact mem_edgeFinset.mp (hEdges ((hW T hT).2 (mem_triEdges.mpr ⟨ha,hb,hab⟩)))
  have hU := union_subset hOD hXD
  obtain ⟨hsize,hR⟩ := refined_catalogue_root_budgets D d M W hD
    (fun T h => ⟨(hW T h).1, (hW T h).2.trans hU⟩) hM
  obtain ⟨K,B,hK,hWcap,_,hsmall,_,_,hFinal⟩ :=
    hcap (Fintype.card V) d W.card 0 0 hn hd₀ hdL hsize (Nat.zero_le _)
  have hWD : W.biUnion triEdges ⊆ D.edgeFinset := by
    intro e he
    obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
    exact hU ((hW T hT).2 he)
  have hs : 2*((Fintype.card V : ℝ)/q) ≤ σ*C.order := by
    unfold Complex.order
    convert mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) using 1
    ring
  obtain ⟨A,hAX,hA,hDeg,hMode⟩ := install_permitted C hd h₂ hreg W (fun T h => hT T h)
    X O hOX hSel D d (M*d) K B hK hD hXD hOD hWD hR hWcap (by
      push_cast at hsmall ⊢
      linarith only [hsmall,hs,show (0 : ℝ) ≤ B by positivity,
        show 0 ≤ (M : ℝ)*d+K by positivity])
  exact ⟨A,hAX,hA,fun w => (hDeg w).trans (by
    have hf := (Nat.le_mul_of_pos_left _ hq).trans hFinal
    omega),hMode⟩

open ComplexIncidence R10 Round8 Round16

theorem install (σ : ℝ) (hσ : 0 < σ) : Install σ := by
  intro ζ hζ hζ₁
  obtain ⟨q,hq⟩ := exists_nat_ge (2/σ)
  have hq' : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq
  have hq₀ : 0 < q := by exact_mod_cast hq'
  have hqσ : 2/(q : ℝ) ≤ σ := (div_le_iff₀ hq').mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ hσ).mp hq)
  obtain ⟨M,hM,ε,hε,hOrd⟩ := ordinary_divisible q hq₀
    ((div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) hq'.le).trans hqσ)
  obtain ⟨L,Nl,hL,hLift⟩ := transfer (M+2) q hq₀ hqσ
  obtain ⟨_,_,Nb,hBud⟩ := eventually_power_ordinary_placement_budgets M 0 ε ζ hM hε hζ (by linarith)
  let g := 1+scaleA M q
  let c := L*g+scaleH M q+1
  have hc : 0 < (c : ℝ) := by dsimp [c]; positivity
  obtain ⟨Nf,hFit⟩ := eventually_atTop.mp (RefinedAbsorption.eventually_rpow_le_mul_rpow
    (show 1-ζ < (1 : ℝ) by linarith)
    (show 0 < min σ 1/(3*(c : ℝ)) by positivity)).natCast_atTop
  refine ⟨3*(c : ℝ),by positivity,max (max Nl Nb) (max Nf 1),?_⟩
  intro n C d₁ d₂ hn hd h₁ h₂ hreg X hXC hXdeg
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
  have ha : 1 ≤ a := Nat.mul_pos (show 0 < g by dsimp [g]; omega) hd0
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
  have hLa : L*a ≤ c*d := by
    dsimp only [a]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right d (by dsimp [c]; omega)
  have hLd : L*a ≤ Fintype.card (Fin n) := by
    have hh := hfit.trans (mul_le_mul_of_nonneg_right (min_le_right σ 1) (Nat.cast_nonneg n))
    rw [one_mul] at hh
    rw [Fintype.card_fin]
    exact hLa.trans (by exact_mod_cast hh)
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
  obtain ⟨O,W,hOP,hOC,hODeg,hW,hM',hSelect⟩ := hOrd n C hOrd₀ hd.degree (by linarith : d₁ ≤ 1/4-σ)
    P X d (M*d) (2*U) (by rw [hP]) hXC hPdeg hXdeg hDx hεn hB rfl hd0 hsmall
  rw [hP] at hOP
  let P' := protectEdges P O
  let : DecidableRel P'.Adj := fun a b => Classical.propDecidable (P'.Adj a b)
  have hPE : P'.edgeFinset = O ∪ X := by
    change (protectEdges P O).edgeFinset = _
    rw [protectEdges_edgeFinset_eq P O (hLoop O hOC),hP]
    ext e
    simp only [mem_union,or_comm]
  have hPD (v : Fin n) : (P'.neighborFinset v).card ≤ a := by
    have hInc := protected_incidence_count P' v
    rw [← hinst] at hInc
    rw [← hInc,hPE,filter_union]
    refine (card_union_le _ _).trans ((Nat.add_le_add (hODeg v) (hXD v)).trans_eq ?_)
    dsimp only [a,g]
    ring
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hinst ▸ hd
  have hEdges := union_subset hOC hXC
  rw [hinst] at hPE hW hSelect hEdges
  obtain ⟨A,hAX,hA,hDegree,hModes⟩ := hLift C (by simpa using hnL) hd' h₂ hreg P' a W X O
    ha hLd hPD
    (by rw [hPE]; let : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
        exact subset_union_right)
    (by rw [hPE]; let : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
        exact subset_union_left)
    hOP hW hEdges hM' hSelect
  rw [← hinst] at hDegree hModes
  refine ⟨A,hA,hAX.symm,?_,hModes⟩
  intro v
  rw [hOrdEq]
  have hb : (((X ∪ A).filter (fun e => v ∈ e)).card : ℝ) ≤ (c : ℝ)*d := by
    exact_mod_cast (hDegree v).trans hLa
  exact hb.trans ((mul_le_mul_of_nonneg_left hdU hc.le).trans_eq (by dsimp only [U]; ring))

theorem enumeration (σ s : ℝ) (hσ : 0 < σ)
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
          |Real.log (exactDesigns C).card-(S-(2/3:ℝ)*m)| ≤ K*C.order^(2-s)) :=
  enumeration_of_install σ s (install σ hσ) hσ hσ₁ hs hs₁

#print axioms DLP.PaperD.last_row
#print axioms DLP.PaperD.permitted_pair
#print axioms DLP.PaperD.permitted_single
#print axioms DLP.PaperD.install_permitted
#print axioms DLP.PaperD.route_sparse
#print axioms DLP.PaperD.ordinary_divisible
#print axioms DLP.PaperD.transfer
#print axioms DLP.PaperD.install
#print axioms DLP.PaperD.enumeration


end DLP.PaperD
end
-- END CHECK
