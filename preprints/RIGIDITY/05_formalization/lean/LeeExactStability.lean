import LeePositiveStability

namespace DLP.PaperC

open Finset SimpleGraph DLP.Structural DLP.S2GraphBridge SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

private def keyLabel {A : Type} (K : Finset A) {q : ℕ} (hq : 0 < q)
    (hK : K.card = q) (a : A) : Fin q :=
  if ha : a ∈ K then Finset.equivFinOfCardEq hK ⟨a,ha⟩ else ⟨0,hq⟩

private theorem keyLabel_iff {A : Type} (K : Finset A) {q : ℕ} (hq : 0 < q)
    (hK : K.card = q) {a b : A} (ha : a ∈ K) (hb : b ∈ K) :
    keyLabel K hq hK a = keyLabel K hq hK b ↔ a = b := by
  rw [keyLabel,dite_eq_left ha,keyLabel,dite_eq_left hb]
  constructor
  · intro h
    exact congrArg Subtype.val ((Finset.equivFinOfCardEq hK).injective h)
  · rintro rfl
    rfl

private theorem key_card_mul {A B : Type} [DecidableEq A]
    (K : Finset A) (X : Finset B) (f : B → A)
    (r : ℕ) (hmap : ∀ u ∈ X, f u ∈ K)
    (hfiber : ∀ b ∈ K, (X.filter fun u => f u = b).card = r) :
    X.card = K.card * r := by
  have he : X.filter (fun u => f u ∈ K) = X := filter_true_of_mem hmap
  rw [← he, ← sum_card_fiberwise_eq_card_filter X K f]
  simp [sum_congr rfl hfiber]

private theorem numbered_fiber_card {A B : Type} [DecidableEq A]
    (K : Finset A) (X : Finset B)
    (f : B → A) {q : ℕ} (hq : 0 < q) (hK : K.card = q)
    (r : ℕ) (hmap : ∀ u ∈ X, f u ∈ K)
    (hfiber : ∀ b ∈ K, (X.filter fun u => f u = b).card = r) (j : Fin q) :
    (X.filter fun u => keyLabel K hq hK (f u) = j).card = r := by
  let b := (Finset.equivFinOfCardEq hK).symm j
  have hj : keyLabel K hq hK b.val = j := by
    rw [keyLabel,dite_eq_left b.property]
    exact (Finset.equivFinOfCardEq hK).apply_symm_apply j
  have he : (X.filter fun u => keyLabel K hq hK (f u) = j) =
      X.filter fun u => f u = b.val := by
    ext u
    simp only [mem_filter]
    by_cases hu : u ∈ X
    · simp only [hu,true_and,← hj,keyLabel_iff K hq hK (hmap u hu) b.property]
    · simp [hu]
  rw [he, hfiber _ b.property]

variable {V : Type} [Fintype V]

private def colorSet (c : V → Fin 4) (i : Fin 4) : Finset V := univ.filter fun u => c u = i

private def missingIn (G : SimpleGraph V) (c : V → Fin 4) (i : Fin 4) (u : V) :
    Finset V := univ.filter fun v => c v = i ∧ ¬ G.Adj u v

@[simp] private theorem mem_colorSet (c : V → Fin 4) (i : Fin 4) (u : V) :
    u ∈ colorSet c i ↔ c u = i := by simp [colorSet]

@[simp] private theorem mem_missingIn (G : SimpleGraph V) (c : V → Fin 4) (i : Fin 4)
    (u v : V) : v ∈ missingIn G c i u ↔ c v = i ∧ ¬ G.Adj u v := by simp [missingIn]

private theorem sum_zero_same_zero (i : Fin 4) : color i + color i + color 0 = 0 := by
  revert i
  decide

private theorem sum_zero_distinct_positive (i j k : Fin 4)
    (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    color i + color j + color k = 0 := by
  revert i j k
  decide

set_option maxHeartbeats 3000000 in
/-- The exact missing degrees and closure on Lee-bad triples
determine the three block systems, including singleton blocks. -/
private theorem exact_lee_skeleton (G : SimpleGraph V) (c : V → Fin 4) (m r : ℕ)
    (hm : 0 < m) (hr : 0 < r) (hsize : ∀ i, (colorSet c i).card = m)
    (hdeg : ∀ i u, (missingIn G c i u).card = r)
    (hclose : ∀ u v w, color (c u)+color (c v)+color (c w) = 0 →
      ¬ G.Adj u v → ¬ G.Adj v w → ¬ G.Adj u w) :
    ∃ (q : ℕ) (L : LeeBlockLabels V q), 0 < q ∧ m = q*r ∧
      L.colour = c ∧ L.Balanced r ∧ G = L.graph := by
  let X := colorSet c
  let N := missingIn G c
  let R (u v : V) := ¬ G.Adj u v
  have hsym {u v : V} (h : R u v) : R v u := fun huv => h huv.symm
  have hrefl (u : V) : R u u := G.loopless.irrefl u
  have hx {i : Fin 4} {u : V} : u ∈ X i ↔ c u = i := mem_colorSet c i u
  have hn {i : Fin 4} {u v : V} : v ∈ N i u ↔ c v = i ∧ R u v :=
    mem_missingIn G c i u v
  let pick (i : Fin 4) (u : V) := ((card_pos.mp (by rw [show (N i u).card = r from hdeg i u]; exact hr))).choose
  have hpick (i : Fin 4) (u : V) : c (pick i u) = i ∧ R u (pick i u) := by
    apply hn.mp
    exact (card_pos.mp (by rw [show (N i u).card = r from hdeg i u]; exact hr)).choose_spec
  have hclose₀ {u v w : V} (huv : c u = c v) (hw : c w = 0) (hu : R u v) (hv : R v w) :
      R u w := hclose u v w (by rw [huv,hw]; exact sum_zero_same_zero _) hu hv
  have hclose₁ {u v w : V} (huw : c u = c w) (hv : c v = 0) (h₁ : R u v) (h₂ : R v w) :
      R u w := hclose u v w (by rw [huw,hv,add_right_comm]; exact sum_zero_same_zero _) h₁ h₂
  have hcross {u v w : V} (hu : c u ≠ 0) (hv : c v ≠ 0) (hw : c w ≠ 0)
      (huv : c u ≠ c v) (huw : c u ≠ c w) (hvw : c v ≠ c w)
      (h₁ : R u v) (h₂ : R v w) : R u w :=
    hclose u v w (sum_zero_distinct_positive _ _ _ hu hv hw huv huw hvw) h₁ h₂
  have hns₀ {u v : V} (hc : c u = c v) (h : R u v) : N 0 u = N 0 v := by
    ext w
    simp only [hn]
    exact ⟨fun ⟨hw,hu⟩ => ⟨hw,hclose₀ hc.symm hw (hsym h) hu⟩,
      fun ⟨hw,hv⟩ => ⟨hw,hclose₀ hc hw h hv⟩⟩
  have hwithin {u v w : V} (huv : c u = c v) (hvw : c v = c w)
      (h₁ : R u v) (h₂ : R v w) : R u w := by
    have h₃ : N 0 u = N 0 w := (hns₀ huv h₁).trans (hns₀ hvw h₂)
    obtain ⟨hz,huz⟩ := hpick 0 u
    have hwz := (hn.mp (h₃ ▸ hn.mpr ⟨hz,huz⟩ : pick 0 u ∈ N 0 w)).2
    exact hclose₁ (huv.trans hvw) hz huz (hsym hwz)
  have hinternal {i : Fin 4} {u v : V} (hu : c u = i) (hv : c v = i) :
      R u v ↔ N i u = N i v := by
    constructor
    · intro h
      ext w
      simp only [hn]
      exact ⟨fun ⟨hw,huw⟩ => ⟨hw,hwithin (hv.trans hu.symm) (hu.trans hw.symm) (hsym h) huw⟩,
        fun ⟨hw,hvw⟩ => ⟨hw,hwithin (hu.trans hv.symm) (hv.trans hw.symm) h hvw⟩⟩
    · intro h
      exact hsym ((hn.mp (h ▸ hn.mpr ⟨hu,hrefl u⟩ : u ∈ N i v)).2)
  have hpartner {i : Fin 4} {z u : V} (hz : c z = 0) (hu : c u = i) :
      R z u ↔ N i z = N i u := by
    constructor
    · intro h
      ext v
      simp only [hn]
      refine ⟨fun ⟨hv,hzv⟩ => ⟨hv,hclose₁ (hu.trans hv.symm) hz (hsym h) hzv⟩,?_⟩
      exact fun ⟨hv,huv⟩ => ⟨hv,hsym (hclose₀ (hv.trans hu.symm) hz (hsym huv) (hsym h))⟩
    · intro h
      exact (hn.mp (h.symm ▸ hn.mpr ⟨hu,hrefl u⟩ : u ∈ N i z)).2
  let I (i : Fin 4) := (X i).image (N i)
  have himap {i : Fin 4} {u : V} (hu : c u = i) : N i u ∈ I i :=
    mem_image.mpr ⟨u,hx.mpr hu,rfl⟩
  have hzmap {i : Fin 4} {z : V} (hz : c z = 0) : N i z ∈ I i := by
    obtain ⟨hu,hzu⟩ := hpick i z
    rw [(hpartner hz hu).mp hzu]
    exact himap hu
  have hifiber (i : Fin 4) (B : Finset V) (hB : B ∈ I i) :
      ((X i).filter fun u => N i u = B).card = r := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hB
    have he : ((X i).filter fun u => N i u = N i v) = N i v := by
      ext u
      simp only [mem_filter,hx,hn]
      exact and_congr_right fun hu => ((hinternal hu (hx.mp hv)).symm.trans ⟨hsym,hsym⟩)
    rw [he, hdeg]
  have hzfiber (i : Fin 4) (B : Finset V) (hB : B ∈ I i) :
      ((X 0).filter fun z => N i z = B).card = r := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hB
    have he : ((X 0).filter fun z => N i z = N i v) = N 0 v := by
      ext z
      simp only [mem_filter,hx,hn]
      exact and_congr_right fun hz => ((hpartner hz (hx.mp hv)).symm.trans ⟨hsym,hsym⟩)
    rw [he, hdeg]
  let q := (I 0).card
  have hiCount (i : Fin 4) : m = (I i).card*r := by
    rw [← hsize i]
    exact key_card_mul (I i) (X i) (N i) r (fun u hu => himap (hx.mp hu)) (hifiber i)
  have hqr : m = q*r := hiCount 0
  have hq : 0 < q := by
    by_contra h
    have hq0 : q = 0 := by omega
    rw [hq0,zero_mul] at hqr
    omega
  have hiNum (i : Fin 4) : (I i).card = q :=
    Nat.eq_of_mul_eq_mul_right hr ((hiCount i).symm.trans hqr)
  let P (u : V) := if c u = 1 then N 1 (pick 2 u) else N 1 u
  have hb23 {u v : V} (hu : c u = 2) (hv : c v = 3) :
      R u v ↔ P u = P v := by
    have hu' : P u = N 1 u := by simp [P,hu]
    have hv' : P v = N 1 v := by simp [P,hv]
    rw [hu',hv']
    constructor
    · intro h
      ext w
      simp only [hn]
      by_cases hw : c w = 1
      · rw [and_iff_right hw,and_iff_right hw]
        exact ⟨fun hu₁ => hcross (by simp [hv]) (by simp [hu]) (by simp [hw])
            (by simp [hv,hu]) (by simp [hv,hw]) (by simp [hu,hw]) (hsym h) hu₁,
          fun hv₁ => hcross (by simp [hu]) (by simp [hv]) (by simp [hw])
            (by simp [hu,hv]) (by simp [hu,hw]) (by simp [hv,hw]) h hv₁⟩
      · simp [hw]
    · intro h
      obtain ⟨hw,huw⟩ := hpick 1 u
      have hvw := (hn.mp (h ▸ hn.mpr ⟨hw,huw⟩ : pick 1 u ∈ N 1 v)).2
      exact hcross (by simp [hu]) (by simp [hw]) (by simp [hv])
        (by simp [hu,hw]) (by simp [hu,hv]) (by simp [hw,hv]) huw (hsym hvw)
  have hb13 {u v : V} (hu : c u = 1) (hv : c v = 3) :
      R u v ↔ P u = P v := by
    obtain ⟨hx₂,hux⟩ := hpick 2 u
    have hp : P u = P (pick 2 u) := by simp [P,hu,hx₂]
    rw [hp, ← hb23 hx₂ hv]
    exact ⟨fun huv => hcross (by simp [hx₂]) (by simp [hu]) (by simp [hv])
        (by simp [hx₂,hu]) (by simp [hx₂,hv]) (by simp [hu,hv]) (hsym hux) huv,
      fun hxv => hcross (by simp [hu]) (by simp [hx₂]) (by simp [hv])
        (by simp [hu,hx₂]) (by simp [hu,hv]) (by simp [hx₂,hv]) hux hxv⟩
  have hb12 {u v : V} (hu : c u = 1) (hv : c v = 2) :
      R u v ↔ P u = P v := by
    obtain ⟨hw,hvw⟩ := hpick 3 v
    have he := (hb23 hv hw).mp hvw
    rw [he, ← hb13 hu hw]
    exact ⟨fun huv => hcross (by simp [hu]) (by simp [hv]) (by simp [hw])
        (by simp [hu,hv]) (by simp [hu,hw]) (by simp [hv,hw]) huv hvw,
      fun huw => hcross (by simp [hu]) (by simp [hw]) (by simp [hv])
        (by simp [hu,hw]) (by simp [hu,hv]) (by simp [hw,hv]) huw (hsym hvw)⟩
  have hb {u v : V} (hu : c u ≠ 0) (hv : c v ≠ 0) (huv : c u ≠ c v) :
      R u v ↔ P u = P v := by
    generalize hi : c u = i at hu huv
    generalize hj : c v = j at hv huv
    have swap (p : R v u ↔ P v = P u) : R u v ↔ P u = P v :=
      ⟨fun h => (p.mp (hsym h)).symm,fun h => hsym (p.mpr h.symm)⟩
    fin_cases i <;> fin_cases j <;> first
    | exact (hu (by decide)).elim
    | exact (hv (by decide)).elim
    | exact (huv (by decide)).elim
    | exact hb12 hi hj
    | exact hb13 hi hj
    | exact swap (hb12 hj hi)
    | exact hb23 hi hj
    | exact swap (hb13 hj hi)
    | exact swap (hb23 hj hi)
  let J := (X 2).image P
  have hpmap {u : V} (hu : c u ≠ 0) : P u ∈ J := by
    by_cases hu₂ : c u = 2
    · exact mem_image.mpr ⟨u,hx.mpr hu₂,rfl⟩
    · obtain ⟨hv,huv⟩ := hpick 2 u
      exact mem_image.mpr ⟨pick 2 u,hx.mpr hv,
        ((hb hu (by simp [hv]) (by simpa [hv] using hu₂)).mp huv).symm⟩
  have hpfiber (i : Fin 4) (hi : i ≠ 0) (B : Finset V) (hB : B ∈ J) :
      ((X i).filter fun u => P u = B).card = r := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hB
    have hv₂ : c v = 2 := hx.mp hv
    have hrep : ∃ w : V, c w ≠ 0 ∧ c w ≠ i ∧ P w = P v := by
      by_cases h₂ : i = 2
      · obtain ⟨hw,hvw⟩ := hpick 3 v
        exact ⟨pick 3 v,by simp [hw],by simp [hw,h₂],((hb23 hv₂ hw).mp hvw).symm⟩
      · exact ⟨v,by simp [hv₂],by simpa [hv₂,eq_comm] using h₂,rfl⟩
    obtain ⟨w,hw,hwi,he⟩ := hrep
    have hF : ((X i).filter fun u => P u = P v) = N i w := by
      ext u
      simp only [mem_filter,hx,hn,← he]
      exact and_congr_right fun hu =>
        ((hb (by simpa only [hu] using hi) hw (by simpa only [hu] using Ne.symm hwi)).symm.trans
          ⟨hsym,hsym⟩)
    rw [hF, hdeg]
  have hjNum : J.card = q := by
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [← hqr, ← hsize 2]
    exact (key_card_mul J (X 2) P r
      (fun u hu => hpmap (by rw [hx.mp hu]; decide)) (hpfiber 2 (by decide))).symm
  let L : LeeBlockLabels V q :=
    ⟨c,fun u => keyLabel (I (c u)) hq (hiNum (c u)) (N (c u) u),
      fun i z => keyLabel (I i) hq (hiNum i) (N i z),
      fun u => keyLabel J hq hjNum (P u)⟩
  refine ⟨q,L,hq,hqr,rfl,⟨?_,?_,?_⟩,?_⟩
  · intro i j
    have he : (univ.filter fun u => L.colour u = i ∧ L.internal u = j) =
        (X i).filter fun u => keyLabel (I i) hq (hiNum i) (N i u) = j := by
      ext u
      simp only [mem_filter,mem_univ,true_and,hx]
      exact and_congr_right fun hu => by
        change c u = i at hu
        simp [L,hu]
    rw [he]
    exact numbered_fiber_card _ _ _ hq _ r (fun u hu => himap (hx.mp hu)) (hifiber i) j
  · intro i _ j
    simpa only [L, X, colorSet, filter_filter] using
      numbered_fiber_card (I i) (X 0) (N i) hq (hiNum i) r
        (fun z hz => hzmap (hx.mp hz)) (hzfiber i) j
  · intro i hi j
    simpa only [L, X, colorSet, filter_filter] using numbered_fiber_card J (X i) P hq hjNum r
      (fun u hu => hpmap (by rw [hx.mp hu]; exact hi)) (hpfiber i hi) j
  · have hzeroSide {z v : V} (hz : c z = 0) (hv : c v ≠ 0) :
        R z v ↔ L.side z (c v) = L.side v (c z) := by
      have hne : c z ≠ c v := by simpa [hz] using Ne.symm hv
      have hne' : c v ≠ c z := hne.symm
      have hlabel := keyLabel_iff (I (c v)) hq (hiNum (c v)) (hzmap hz) (himap rfl)
      rw [show L.side z (c v) = L.partner (c v) z by
          simp only [LeeBlockLabels.side,L,ite_eq_right hne,ite_eq_left hz],
        show L.side v (c z) = L.internal v by
          simp only [LeeBlockLabels.side,L,ite_eq_right hne',ite_eq_right hv,ite_eq_left hz]]
      exact (hpartner hz rfl).trans hlabel.symm
    have hside (u v : V) : R u v ↔ L.side u (c v) = L.side v (c u) := by
      by_cases he : c u = c v
      · have hl := keyLabel_iff (I (c v)) hq (hiNum (c v)) (himap he) (himap rfl)
        rw [show L.side u (c v) = L.internal u by simp [LeeBlockLabels.side,L,he],
          show L.side v (c u) = L.internal v by simp [LeeBlockLabels.side,L,he]]
        simpa only [L,he] using (hinternal he rfl).trans hl.symm
      · by_cases hu : c u = 0
        · exact hzeroSide hu (by simpa [hu,eq_comm] using he)
        · by_cases hv : c v = 0
          · have hz := hzeroSide hv hu
            exact ⟨fun h => (hz.mp (hsym h)).symm,fun h => hsym (hz.mpr h.symm)⟩
          · rw [show L.side u (c v) = L.positive u by simp [LeeBlockLabels.side,L,he,hu,hv],
              show L.side v (c u) = L.positive v by simp [LeeBlockLabels.side,L,Ne.symm he,hu,hv]]
            exact (hb hu hv he).trans (keyLabel_iff J hq hjNum (hpmap hu) (hpmap hv)).symm
    ext u v
    change G.Adj u v ↔ L.side u (c v) ≠ L.side v (c u)
    simpa only [R,not_not] using (hside u v).not

private theorem missingIn_card_eq (C : Complex V) (c : V → Fin 4) (i : Fin 4) (u : V) :
    (missingIn C.graph c i u).card = leeMissingCount C c u i := by
  unfold leeMissingCount
  congr 1
  ext w
  simp only [mem_missingIn,mem_sdiff,Complex.mem_nbrs]
  change (c w = i ∧ ¬ C.graph.Adj u w) ↔ w ∈ colorSet c i ∧ ¬ C.graph.Adj u w
  rw [mem_colorSet]

private theorem extraForbidden_eq_empty_of_support (C : Complex V) (c : V → Fin 4)
    (h : ∀ T : Finset V, T ∈ C.faces ↔ C.graph.IsNClique 3 T ∧ (∑ v ∈ T, color (c v)) ≠ 0) :
    leeExtraForbiddenTriangles C c = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro T hT
  have hh := mem_filter.mp hT
  exact hh.2.1 ((h T).mpr ⟨mem_cliqueFinset_iff.mp hh.1,hh.2.2⟩)

/-- At zero slack the host itself is a balanced Lee block model
for every positive missing-degree budget. -/
theorem lee_zero_slack_stability [LinearOrder V] (C : Complex V) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0) (D M : ℕ)
    (hclass : ∀ i, 4*D+1 < Fintype.card (ColourClass c i))
    (hD : ∀ u, Fintype.card V-(C.nbrs u).card ≤ D)
    (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (hs : 2*(D : ℝ)+4*(M : ℝ)-(Fintype.card V : ℝ) = 0) (hDpos : 0 < D) :
    ∃ (q r : ℕ) (L : LeeBlockLabels (↥(univ : Finset V)) q),
      0 < q ∧ 0 < r ∧ Fintype.card V = 4*q*r ∧
      L.Balanced r ∧ (Fintype.card V : ℝ)/D = q ∧
      (skeletonDifferences (complexOnVertices C univ).graph L.graph).card = 0 ∧
      (faceDifferences (complexOnVertices C univ) L.complex).card = 0 := by
  obtain ⟨hsize,hdeg,hviol⟩ := lee_zero_slack_extraction_inputs C c hface D M hclass hD hM hs
  have hn : 0 < Fintype.card V := by
    have h := (hclass 0).trans_le (Fintype.card_subtype_le _)
    omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hn
  let r := leeMissingCount C c u 0
  let m := (colorSet c 0).card
  have hDr : (D : ℝ) = 4*(r : ℝ) := by
    have hr := hdeg u 0
    linarith only [show (r : ℝ) = (D : ℝ)/4 from hr]
  have hr : 0 < r := by
    have h := (Nat.cast_pos.mpr hDpos : 0 < (D : ℝ))
    exact Nat.cast_pos.mp (show 0 < (r : ℝ) by linarith only [h,hDr])
  have hsize' (i : Fin 4) : (colorSet c i).card = Fintype.card (ColourClass c i) :=
    (Fintype.card_of_subtype _ (fun v => mem_colorSet c i v)).symm
  have hm : 0 < m := by
    dsimp only [m]
    rw [hsize']
    exact (hclass 0).trans' (by omega)
  have hcard (i : Fin 4) : (colorSet c i).card = m := by
    dsimp only [m]
    rw [hsize',hsize']
    exact_mod_cast (hsize i).trans (hsize 0).symm
  have hdegree (i : Fin 4) (v : V) : (missingIn C.graph c i v).card = r := by
    rw [missingIn_card_eq]
    exact_mod_cast (hdeg v i).trans (hdeg u 0).symm
  obtain ⟨q,L,hq,_,hc,hbal,hgraph⟩ :=
    exact_lee_skeleton C.graph c m r hm hr hcard hdegree
      (fun a b d => lee_zero_rooted_missing_trans C c hviol a b d)
  let K := L.onVertices (univ : Finset V)
  have hfull (p : V → Prop) [DecidablePred p] :
      ((univ : Finset (↥(univ : Finset V))).filter fun u => p u.val).card =
        (univ.filter p).card := by
    let f : (↥(univ : Finset V)) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    have hm' : ((univ : Finset (↥(univ : Finset V))).filter fun u => p u.val).map f =
        univ.filter p := by
      ext v
      simp only [mem_map,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact hw
      · intro hv
        exact ⟨⟨v,mem_univ v⟩,hv,rfl⟩
    rw [← hm',card_map]
  have hbalK : K.Balanced r := by
    constructor
    · intro i b
      exact (hfull _).trans (hbal.internal_card i b)
    · intro j hj b
      exact (hfull _).trans (hbal.partner_card j hj b)
    · intro i hi b
      exact (hfull _).trans (hbal.positive_card i hi b)
  have hsk : (skeletonDifferences (complexOnVertices C univ).graph K.graph).card = 0 := by
    apply Nat.eq_zero_of_le_zero
    simpa [K,hgraph,skeletonDifferences] using skeleton_budget_onVertices C L univ
  have hnil := extraForbidden_eq_empty_of_support C c (lee_zero_slack_face_support C c hface D M hclass hD hM hs)
  obtain ⟨hf,hbudget⟩ := lee_faces_onVertices C c univ hface
  have hfa : (faceDifferences (complexOnVertices C univ) K.complex).card = 0 := by
    have h := lee_face_edits (complexOnVertices C univ) (fun v => c v.val) K ∅ hf
      (fun v _ => congrFun hc.symm v.val)
    rw [hsk,card_empty,zero_mul,zero_mul,zero_add,zero_add] at h
    exact Nat.eq_zero_of_le_zero (h.trans (by simpa only [hnil,card_empty] using hbudget))
  have horder : Fintype.card V = 4*q*r := by simpa only [mul_assoc] using L.order_card hbal
  have hratio : (Fintype.card V : ℝ)/D = q := by
    apply (div_eq_iff (Nat.cast_pos.mpr hDpos : 0 < (D : ℝ)).ne').mpr
    rw [horder,Nat.cast_mul,Nat.cast_mul,hDr]
    norm_num
    ring
  exact ⟨q,r,K,hq,hr,horder,hbalK,hratio,hsk,hfa⟩

/-- The two stability branches have the same constants for all orders. -/
theorem lee_mixed_stability (η : ℝ) (hη : 0 < η) :
    ∃ (K δ : ℝ), 0 < K ∧ 0 < δ ∧
      ∀ (V : Type) [Fintype V] [LinearOrder V] (C : Complex V) (c : V → Fin 4)
        (_hface : ∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0)
        (D M : ℕ) (_hclass : ∀ i, 4*D+1 < Fintype.card (ColourClass c i))
        (_hD : ∀ u, Fintype.card V-(C.nbrs u).card ≤ D)
        (_hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M),
        let n := Fintype.card V
        let s := 2*(D : ℝ)+4*(M : ℝ)-n
        η*n ≤ D → s ≤ δ*n →
        0 ≤ s ∧
        ∃ (U : Finset V) (q r : ℕ) (L : LeeBlockLabels (↥U) q),
          let ε := Real.sqrt (s/n)
          0 < q ∧ 0 < r ∧ U.card = 4*q*r ∧ n-U.card < 4*q ∧
          L.Balanced r ∧ |(n : ℝ)/D-(q : ℝ)| ≤ K*ε ∧
          ((skeletonDifferences (complexOnVertices C U).graph L.graph).card : ℝ) ≤ K*ε*n^2 ∧
          ((faceDifferences (complexOnVertices C U) L.complex).card : ℝ) ≤ K*ε*n^3 := by
  obtain ⟨K,δ,hK,hδ,hpos⟩ := lee_positive_slack_stability η hη
  refine ⟨K,δ,hK,hδ,?_⟩
  intro V _ _ C c hface D M hclass hD hM n s hηD hsδ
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
    have hn : 0 < n := by
      have h := (hclass 0).trans_le (Fintype.card_subtype_le _)
      omega
    have hDpos : 0 < D := Nat.cast_pos.mp
      ((mul_pos hη (Nat.cast_pos.mpr hn)).trans_le hηD)
    obtain ⟨q,r,L,hq,hr,hcard,hbal,hquot,hsk,hfa⟩ :=
      lee_zero_slack_stability C c hface D M hclass hD hM hs₀ hDpos
    refine ⟨univ,q,r,L,hq,hr,?_,?_,hbal,?_,?_,?_⟩
    · rw [card_univ,hcard]
    · simpa only [n,card_univ,Nat.sub_self] using Nat.mul_pos (by decide : 0 < 4) hq
    · simp [n,hquot,hs₀]
    · simp [hsk,hs₀]
    · simp [hfa,hs₀]

#print axioms exact_lee_skeleton
#print axioms lee_zero_slack_stability
#print axioms lee_mixed_stability

end
end DLP.PaperC
