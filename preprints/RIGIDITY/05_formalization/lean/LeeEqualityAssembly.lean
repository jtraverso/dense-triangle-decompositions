import LeeAssemblyCounts

namespace DLP.PaperC

open Finset SimpleGraph DLP.Structural SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

/-- Three label systems for the S2 model. A positive internal label is
also its label in the corresponding zero-to-positive system. -/
structure LeeBlockLabels (V : Type) (q : ℕ) where
  colour : V → Fin 4
  internal : V → Fin q
  partner : Fin 4 → V → Fin q
  positive : V → Fin q

namespace LeeBlockLabels

variable {V : Type} {q : ℕ}

def side (L : LeeBlockLabels V q) (u : V) (j : Fin 4) : Fin q :=
  if L.colour u = j then L.internal u
  else if L.colour u = 0 then L.partner j u
  else if j = 0 then L.internal u
  else L.positive u

/-- An edge is absent exactly when the appropriate two block labels
agree. This convention also counts a vertex as its own non-neighbor. -/
def graph (L : LeeBlockLabels V q) : SimpleGraph V where
  Adj u v := L.side u (L.colour v) ≠ L.side v (L.colour u)
  symm.symm _ _ := Ne.symm
  loopless.irrefl _ h := h rfl

theorem adj_iff (L : LeeBlockLabels V q) (u v : V) :
    L.graph.Adj u v ↔ L.side u (L.colour v) ≠ L.side v (L.colour u) := Iff.rfl

variable [Fintype V]

def complex (L : LeeBlockLabels V q) : Complex V where
  graph := L.graph
  faces := (L.graph.cliqueFinset 3).filter fun T => (∑ u ∈ T, color (L.colour u)) ≠ 0
  face_valid _ h := mem_cliqueFinset_iff.mp (mem_filter.mp h).1

theorem mem_complex_faces (L : LeeBlockLabels V q) (T : Finset V) :
    T ∈ L.complex.faces ↔ L.graph.IsNClique 3 T ∧ (∑ u ∈ T, color (L.colour u)) ≠ 0 := by
  simp only [complex, mem_filter, mem_cliqueFinset_iff]

structure Balanced (L : LeeBlockLabels V q) (r : ℕ) : Prop where
  internal_card : ∀ i b, (univ.filter fun u => L.colour u = i ∧ L.internal u = b).card = r
  partner_card : ∀ j ≠ 0, ∀ b, (univ.filter fun u => L.colour u = 0 ∧ L.partner j u = b).card = r
  positive_card : ∀ i ≠ 0, ∀ b, (univ.filter fun u => L.colour u = i ∧ L.positive u = b).card = r

theorem side_card (L : LeeBlockLabels V q) {r : ℕ} (h : L.Balanced r) (i j : Fin 4) (b : Fin q) :
    (univ.filter fun v => L.colour v = i ∧ L.side v j = b).card = r := by
  have useLabel (f : V → Fin q) (hs : ∀ v, L.colour v = i → L.side v j = f v)
      (hcard : (univ.filter fun v => L.colour v = i ∧ f v = b).card = r) :
      (univ.filter fun v => L.colour v = i ∧ L.side v j = b).card = r := by
    have he : (univ.filter fun v => L.colour v = i ∧ L.side v j = b) =
        univ.filter fun v => L.colour v = i ∧ f v = b := by
      ext v
      simp only [mem_filter,mem_univ,true_and]
      by_cases hv : L.colour v = i
      · simp only [hv, true_and, hs v hv]
      · simp only [hv, false_and]
    rw [he]
    exact hcard
  by_cases hij : i = j
  · exact useLabel L.internal (fun v hv => by simp [side,hv,hij]) (h.internal_card i b)
  · by_cases hi : i = 0
    · have hj : j ≠ 0 := fun he => hij (hi.trans he.symm)
      apply useLabel (L.partner j) (fun v hv => by rw [side,hv,ite_eq_right hij,ite_eq_left hi])
      simpa only [hi] using h.partner_card j hj b
    · by_cases hj : j = 0
      · exact useLabel L.internal
          (fun v hv => by rw [side,hv,ite_eq_right hij,ite_eq_right hi,ite_eq_left hj])
          (h.internal_card i b)
      · exact useLabel L.positive (fun v hv => by simp [side,hv,hij,hi,hj]) (h.positive_card i hi b)

theorem colour_card (L : LeeBlockLabels V q) {r : ℕ} (h : L.Balanced r) (i : Fin 4) :
    (univ.filter fun v => L.colour v = i).card = q * r := by
  let X := univ.filter fun v => L.colour v = i
  calc
    X.card = ∑ b : Fin q, (X.filter fun v => L.internal v = b).card :=
      card_eq_sum_card_fiberwise (f := L.internal) (fun _ _ => mem_univ _)
    _ = ∑ _b : Fin q, r := by
      apply sum_congr rfl
      intro b _
      simpa only [X, filter_filter] using h.internal_card i b
    _ = q*r := by simp

theorem closed_missing_colour_card (L : LeeBlockLabels V q) {r : ℕ} (h : L.Balanced r)
    (u : V) (i : Fin 4) :
    (univ.filter fun v => L.colour v = i ∧ ¬L.graph.Adj u v).card = r := by
  have he : (univ.filter fun v => L.colour v = i ∧ ¬L.graph.Adj u v) =
      univ.filter fun v => L.colour v = i ∧ L.side v (L.colour u) = L.side u i := by
    ext v
    simp only [mem_filter,mem_univ,true_and,adj_iff,not_ne_iff]
    constructor <;> rintro ⟨hv,hb⟩ <;> exact ⟨hv,by simpa only [hv] using hb.symm⟩
  rw [he]
  exact L.side_card h i (L.colour u) (L.side u i)

theorem order_card (L : LeeBlockLabels V q) {r : ℕ} (h : L.Balanced r) :
    Fintype.card V = 4 * (q*r) := by
  calc
    Fintype.card V = ∑ i : Fin 4, (univ.filter fun v => L.colour v = i).card :=
      card_eq_sum_card_fiberwise (s := univ) (f := L.colour) (fun _ _ => mem_univ _)
    _ = _ := by simp [L.colour_card h]

theorem closed_missing_card (L : LeeBlockLabels V q) {r : ℕ} (h : L.Balanced r) (u : V) :
    (univ.filter fun v => ¬L.graph.Adj u v).card = 4 * r := by
  let X := univ.filter fun v => ¬L.graph.Adj u v
  calc
    X.card = ∑ i : Fin 4, (X.filter fun v => L.colour v = i).card :=
      card_eq_sum_card_fiberwise (f := L.colour) (fun _ _ => mem_univ _)
    _ = ∑ _i : Fin 4, r := by
      apply sum_congr rfl
      intro i _
      simpa only [X, filter_filter, and_comm] using L.closed_missing_colour_card h u i
    _ = 4*r := by simp

omit [Fintype V] in
private theorem completion_sides (L : LeeBlockLabels V q) (u v w : V)
    (hw : L.colour w = leeCompletion (L.colour u) (L.colour v)) :
    L.side u (L.colour v) = L.side u (L.colour w) ∧
      L.side v (L.colour u) = L.side v (L.colour w) ∧
      L.side w (L.colour u) = L.side w (L.colour v) := by
  obtain ⟨i,hi⟩ : ∃ i, L.colour u = i := ⟨_,rfl⟩
  obtain ⟨j,hj⟩ : ∃ j, L.colour v = j := ⟨_,rfl⟩
  fin_cases i <;> fin_cases j <;> simp [hi,hj,leeCompletion] at hw <;> simp [side,hi,hj,hw]

set_option maxHeartbeats 1400000 in
/-- A graph edge has exactly the missing face completions in its Lee
completion color outside the two excluded blocks. -/
theorem missing_face_card (L : LeeBlockLabels V q) {r : ℕ} (h : L.Balanced r)
    (u v : V) (huv : L.graph.Adj u v) :
    (L.complex.missing u v).card = q*r - 2*r := by
  let k := leeCompletion (L.colour u) (L.colour v)
  let X := univ.filter fun w => L.colour w = k
  let A := univ.filter fun w => L.colour w = k ∧ L.side w (L.colour u) = L.side u (L.colour v)
  let B := univ.filter fun w => L.colour w = k ∧ L.side w (L.colour u) = L.side v (L.colour u)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w hwA hwB
    exact huv (((mem_filter.mp hwA).2.2).symm.trans ((mem_filter.mp hwB).2.2))
  have hsub : A ∪ B ⊆ X := by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩
  have he : L.complex.missing u v = X \ (A ∪ B) := by
    ext w
    rw [Complex.missing, mem_sdiff, L.complex.mem_common, L.complex.mem_link]
    change (L.graph.Adj u w ∧ L.graph.Adj v w) ∧ ¬ L.complex.Tri u v w ↔ w ∈ X \ (A ∪ B)
    by_cases hcolor : L.colour w = k
    · obtain ⟨hu,hv,hw⟩ := L.completion_sides u v w hcolor
      rw [hcolor] at hu hv
      have hA : w ∈ A ↔ ¬L.graph.Adj u w := by simp [A,adj_iff,hcolor,← hu,eq_comm]
      have hB : w ∈ B ↔ ¬L.graph.Adj v w := by simp [B,adj_iff,hcolor,← hv,hw,eq_comm]
      have hnot : ¬L.complex.Tri u v w := by
        intro hf
        have hsum := (L.mem_complex_faces _).mp hf
        obtain ⟨_, hu', hv'⟩ := L.complex.tri_adj hf
        apply hsum.2
        simpa [sum_insert,huv.ne,hu'.ne,hv'.ne,add_assoc] using
          (color_sum_zero_iff_lee_completion _ _ _).mpr hcolor
      simp only [mem_sdiff, X, mem_filter, mem_univ, hcolor, and_self, mem_union, hA, hB]
      tauto
    · have hr : w ∉ X := by simp [X,hcolor]
      simp only [mem_sdiff, hr, false_and, iff_false]
      rintro ⟨⟨huw,hvw⟩,hn⟩
      apply hn
      apply (L.mem_complex_faces _).mpr
      refine ⟨is3Clique_triple_iff.mpr ⟨huv,huw,hvw⟩,?_⟩
      simpa [sum_insert,huv.ne,huw.ne,hvw.ne,add_assoc] using
        (fun hs => hcolor ((color_sum_zero_iff_lee_completion _ _ _).mp hs))
  have hX : X.card = q*r := L.colour_card h k
  have hAc : A.card = r := L.side_card h k (L.colour u) (L.side u (L.colour v))
  have hBc : B.card = r := L.side_card h k (L.colour u) (L.side v (L.colour u))
  rw [he, card_sdiff_of_subset hsub, card_union_of_disjoint hdis, hX, hAc, hBc]
  omega

/-- The two missing budgets of the balanced model attain the mixed
boundary with equality. -/
theorem equality_budget (L : LeeBlockLabels V q) {r : ℕ} (h : L.Balanced r) (hq : 2 ≤ q) :
    2 * (4*r) + 4 * (q*r - 2*r) = Fintype.card V := by
  rw [L.order_card h]
  have hr := Nat.mul_le_mul_right r hq
  omega

private abbrev BlockSystem := {s : Fin 3 × Fin 4 // s.1 = 0 ∨ s.2 ≠ 0}

private def blockOwner (s : BlockSystem) : Fin 4 := if s.val.1 = 1 then 0 else s.val.2

private def oldLabels (L : LeeBlockLabels V q) (s : BlockSystem) : V → Fin q :=
  if s.val.1 = 0 then L.internal else if s.val.1 = 1 then L.partner s.val.2 else L.positive

/-- Original color changes and surplus labels in the block systems
on the new color classes. -/
def rebalanceCost (L : LeeBlockLabels V q) (c : V → Fin 4) (r : ℕ) : ℕ :=
  (univ.filter fun u => L.colour u ≠ c u).card +
    ∑ s : BlockSystem, ∑ b : Fin q,
      ((univ.filter fun u => c u = blockOwner s ∧ L.oldLabels s u = b).card - r)

set_option maxHeartbeats 1500000 in
/-- Use the independently balanced block systems on the recolored
classes, charging every change to a recolored vertex or a surplus
vertex of one of those systems. -/
theorem rebalance (L : LeeBlockLabels V q) (c : V → Fin 4) (r : ℕ)
    (hc : ∀ j, (univ.filter fun u => c u = j).card = q*r) :
    ∃ (K : LeeBlockLabels V q) (S : Finset V), K.colour = c ∧ K.Balanced r ∧
      S.card ≤ L.rebalanceCost c r ∧
        ∀ u ∉ S, L.colour u = K.colour u ∧ ∀ j, L.side u j = K.side u j := by
  let owner := blockOwner
  let old := L.oldLabels
  let X (s : BlockSystem) := univ.filter fun u => c u = owner s
  obtain ⟨b,hb⟩ := lee_balance_block_systems univ c q r hc owner old
  let K : LeeBlockLabels V q :=
    { colour := c
      internal := fun u => b ⟨(0,c u), Or.inl rfl⟩ u
      partner := fun j => if hj : j ≠ 0 then b ⟨(1,j), Or.inr hj⟩ else L.partner j
      positive := fun u => if hu : c u ≠ 0 then b ⟨(2,c u), Or.inr hu⟩ u else L.positive u }
  let R := univ.filter fun u => L.colour u ≠ c u
  let M (s : BlockSystem) := (X s).filter fun u => b s u ≠ old s u
  let S := R ∪ (univ : Finset BlockSystem).biUnion M
  have hn (s : BlockSystem) (j : Fin 4) (f : V → Fin q) (howner : owner s = j)
      (hf : ∀ u, c u = j → f u = b s u) (i : Fin q) :
      (univ.filter fun u => c u = j ∧ f u = i).card = r := by
    have he : (univ.filter fun u => c u = j ∧ f u = i) = (X s).filter fun u => b s u = i := by
      ext u
      by_cases hu : c u = j <;> simp [X,howner,hu,hf]
    rw [he]
    exact (hb s).1 i
  refine ⟨K,S,rfl,⟨?_,?_,?_⟩,?_,?_⟩
  · intro j i
    exact hn ⟨(0,j),Or.inl rfl⟩ j K.internal rfl (fun u hu => by simp [K,hu]) i
  · intro j hj i
    exact hn ⟨(1,j),Or.inr hj⟩ 0 (K.partner j) rfl (fun _ _ => by simp [K,hj]) i
  · intro j hj i
    exact hn ⟨(2,j),Or.inr hj⟩ j K.positive rfl (fun u hu => by simp [K,hu,hj]) i
  · calc
      S.card ≤ R.card + ((univ : Finset BlockSystem).biUnion M).card := card_union_le _ _
      _ ≤ R.card + ∑ s, (M s).card := Nat.add_le_add_left card_biUnion_le _
      _ ≤ L.rebalanceCost c r := by
        have hsum : (∑ s : BlockSystem, (M s).card) ≤
            ∑ s : BlockSystem, ∑ i : Fin q, (((X s).filter fun u => old s u = i).card - r) :=
          sum_le_sum fun s _ => (hb s).2
        simpa only [rebalanceCost,old,owner,X,filter_filter,R] using
          Nat.add_le_add_left hsum R.card
  · intro u hu
    have hcu : L.colour u = c u := by
      by_contra h
      exact hu (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    have hs (s : BlockSystem) (hsu : c u = owner s) : b s u = old s u := by
      by_contra h
      have hm : u ∈ M s := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsu⟩,h⟩
      exact hu (mem_union_right _ (mem_biUnion.mpr ⟨s,mem_univ _,hm⟩))
    have hi : K.internal u = L.internal u := by
      simpa [K,old,oldLabels] using hs ⟨(0,c u),Or.inl rfl⟩ rfl
    have hp : K.positive u = L.positive u := by
      by_cases hz : c u = 0
      · simp [K,hz]
      · simpa [K,hz,old,oldLabels] using hs ⟨(2,c u),Or.inr hz⟩ rfl
    have hz (j : Fin 4) (hzero : c u = 0) : K.partner j u = L.partner j u := by
      by_cases hj : j = 0
      · simp [K,hj]
      · simpa [K,hj,old,oldLabels] using
          hs ⟨(1,j),Or.inr hj⟩ (by simpa [owner,blockOwner] using hzero)
    refine ⟨hcu, fun j => ?_⟩
    unfold side
    rw [hcu]
    change (if c u = j then L.internal u else if c u = 0 then L.partner j u
      else if j = 0 then L.internal u else L.positive u) =
      (if c u = j then K.internal u else if c u = 0 then K.partner j u
      else if j = 0 then K.internal u else K.positive u)
    by_cases hj : c u = 0
    · simp [hj,hi,hz j hj]
    · simp [hj,hi,hp]

end LeeBlockLabels

section Edits

variable {V : Type} [Fintype V]

/-- The unordered skeleton differences, with loops excluded. -/
def skeletonDifferences (G H : SimpleGraph V) : Finset (Finset V) :=
  (univ.powersetCard 2).filter fun P => ¬(G.IsNClique 2 P ↔ H.IsNClique 2 P)

theorem mem_skeletonDifferences_pair (G H : SimpleGraph V) (u v : V) (hne : u ≠ v) :
    ({u,v} : Finset V) ∈ skeletonDifferences G H ↔ ¬(G.Adj u v ↔ H.Adj u v) := by
  simp [skeletonDifferences, mem_powersetCard, isNClique_iff, card_pair hne, hne]

theorem skeletonDifferences_triangle_inequality (G H K : SimpleGraph V) :
    (skeletonDifferences G K).card ≤
      (skeletonDifferences G H).card + (skeletonDifferences H K).card := by
  have hs : skeletonDifferences G K ⊆ skeletonDifferences G H ∪ skeletonDifferences H K := by
    intro P hP
    simp only [skeletonDifferences, mem_filter, mem_union] at hP ⊢
    tauto
  exact (card_le_card hs).trans (card_union_le _ _)

/-- A skeleton change between two block models must meet a vertex
whose color or block labels changed. -/
theorem lee_skeleton_edits_of_moved {q : ℕ} (L K : LeeBlockLabels V q) (S : Finset V)
    (hstable : ∀ u ∉ S, L.colour u = K.colour u ∧ ∀ j, L.side u j = K.side u j) :
    (skeletonDifferences L.graph K.graph).card ≤ S.card * Fintype.card V := by
  let touched := image₂ (fun u v : V => ({u,v} : Finset V)) S univ
  have hs : skeletonDifferences L.graph K.graph ⊆ touched := by
    intro P hP
    have hcard := (mem_powersetCard.mp (mem_filter.mp hP).1).2
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hcard
    by_cases hu : u ∈ S
    · exact mem_image₂.mpr ⟨u,hu,v,mem_univ _,rfl⟩
    by_cases hv : v ∈ S
    · exact mem_image₂.mpr ⟨v,hv,u,mem_univ _,pair_comm v u⟩
    have ⟨hcu, hbu⟩ := hstable u hu
    have ⟨hcv, hbv⟩ := hstable v hv
    have he : L.graph.Adj u v ↔ K.graph.Adj u v := by
      rw [L.adj_iff, K.adj_iff, hcu, hcv, hbu, hbv]
    exact ((mem_skeletonDifferences_pair L.graph K.graph u v huv).mp hP he).elim
  exact (card_le_card hs).trans (by
    simpa only [card_univ] using card_image₂_le (fun u v : V => ({u,v} : Finset V)) S univ)

def faceDifferences (C H : Complex V) : Finset (Finset V) :=
  (C.faces \ H.faces) ∪ (H.faces \ C.faces)

set_option maxHeartbeats 1800000 in
/-- Outside the triples that meet a recolored vertex or an edited
pair, only previously forbidden Lee faces can change. -/
theorem lee_face_edits {q : ℕ} (C : Complex V) (c : V → Fin 4) (L : LeeBlockLabels V q)
    (S : Finset V) (hface : ∀ T ∈ C.faces, (∑ u ∈ T, color (c u)) ≠ 0)
    (hstable : ∀ u ∉ S, c u = L.colour u) :
    (faceDifferences C L.complex).card ≤
      S.card * (Fintype.card V)^2 +
        (skeletonDifferences C.graph L.graph).card * Fintype.card V +
          (leeExtraForbiddenTriangles C c).card := by
  let E := skeletonDifferences C.graph L.graph
  let hit (T : Finset V) := (∃ u ∈ S, u ∈ T) ∨ ∃ P ∈ E, P ⊆ T
  let A := (faceDifferences C L.complex).filter hit
  let B := leeExtraForbiddenTriangles C c
  have hAB : faceDifferences C L.complex ⊆ A ∪ B := by
    intro T hT
    by_cases hhit : hit T
    · exact mem_union_left _ (mem_filter.mpr ⟨hT,hhit⟩)
    apply mem_union_right
    have hsum : (∑ u ∈ T, color (c u)) = ∑ u ∈ T, color (L.colour u) := by
      apply sum_congr rfl
      intro u hu
      rw [hstable u (fun huS => hhit (Or.inl ⟨u,huS,hu⟩))]
    have hadj (u v : V) (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) :
        C.graph.Adj u v ↔ L.graph.Adj u v := by
      by_contra hh
      have he : ({u,v} : Finset V) ∈ E :=
        (mem_skeletonDifferences_pair C.graph L.graph u v hne).mpr hh
      exact hhit (Or.inr ⟨{u,v}, he, by simp [insert_subset_iff,hu,hv]⟩)
    have hclique : C.graph.IsNClique 3 T ↔ L.graph.IsNClique 3 T := by
      rw [isNClique_iff, isNClique_iff]
      constructor
      · intro h
        exact ⟨fun _ hu _ hv huv => (hadj _ _ hu hv huv).mp (h.1 hu hv huv),h.2⟩
      · intro h
        exact ⟨fun _ hu _ hv huv => (hadj _ _ hu hv huv).mpr (h.1 hu hv huv),h.2⟩
    rcases mem_union.mp hT with hT | hT
    · obtain ⟨hC,hL⟩ := mem_sdiff.mp hT
      exact (hL ((L.mem_complex_faces T).mpr
        ⟨hclique.mp (C.face_valid T hC), hsum ▸ hface T hC⟩)).elim
    · obtain ⟨hL,hC⟩ := mem_sdiff.mp hT
      obtain ⟨hc,hn⟩ := (L.mem_complex_faces T).mp hL
      exact mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (hclique.mpr hc), hC,hsum.symm ▸ hn⟩
  have hA : A.card ≤ S.card * (Fintype.card V)^2 + E.card * Fintype.card V := by
    simpa only [card_univ] using
      (lee_face_edit_incidence_bound univ S E A
        (fun T hT => by
          refine ⟨?_,subset_univ _⟩
          rcases mem_union.mp (mem_filter.mp hT).1 with hC | hL
          · exact (C.face_valid T (mem_sdiff.mp hC).1).card_eq
          · exact (L.complex.face_valid T (mem_sdiff.mp hL).1).card_eq)
        (fun _ hP => (mem_powersetCard.mp (mem_filter.mp hP).1).2)
        (fun _ hT => (mem_filter.mp hT).2))
  exact (card_le_card hAB).trans ((card_union_le _ _).trans (Nat.add_le_add_right hA _))

/-- The model's final costs in terms of the pre-rounding skeleton
error, the set of moved vertices, and the old forbidden Lee faces. -/
theorem lee_model_edit_budget {q : ℕ} (C : Complex V) (L K : LeeBlockLabels V q) (S : Finset V)
    (hface : ∀ T ∈ C.faces, (∑ u ∈ T, color (L.colour u)) ≠ 0)
    (hstable : ∀ u ∉ S, L.colour u = K.colour u ∧ ∀ j, L.side u j = K.side u j) :
    let n := Fintype.card V
    let e := (skeletonDifferences C.graph L.graph).card + S.card*n
    (skeletonDifferences C.graph K.graph).card ≤ e ∧
      (faceDifferences C K.complex).card ≤
        S.card*n^2 + e*n + (leeExtraForbiddenTriangles C L.colour).card := by
  intro n e
  have he : (skeletonDifferences C.graph K.graph).card ≤ e :=
    (skeletonDifferences_triangle_inequality C.graph L.graph K.graph).trans
      (Nat.add_le_add_left (lee_skeleton_edits_of_moved L K S hstable) _)
  have hf := lee_face_edits C L.colour K S hface (fun u hu => (hstable u hu).1)
  exact ⟨he,hf.trans (by gcongr)⟩

/-- Assemble the balanced Lee model on the rounded vertex type,
with finite bounds for its skeleton and face edit distances. -/
theorem lee_assemble_rounded_model {q : ℕ} (C : Complex V) (L : LeeBlockLabels V q)
    (c : V → Fin 4) (r : ℕ) (hc : ∀ j, (univ.filter fun u => c u = j).card = q*r)
    (hface : ∀ T ∈ C.faces, (∑ u ∈ T, color (L.colour u)) ≠ 0) :
    let n := Fintype.card V
    let b := L.rebalanceCost c r
    let e := (skeletonDifferences C.graph L.graph).card + b*n
    ∃ K : LeeBlockLabels V q, K.colour = c ∧ K.Balanced r ∧
      (skeletonDifferences C.graph K.graph).card ≤ e ∧
      (faceDifferences C K.complex).card ≤ b*n^2 + e*n + (leeExtraForbiddenTriangles C L.colour).card := by
  intro n b e
  obtain ⟨K,S,hK,hbal,hS,hstable⟩ := L.rebalance c r hc
  obtain ⟨he,hf⟩ := lee_model_edit_budget C L K S hface hstable
  have he' : (skeletonDifferences C.graph L.graph).card + S.card*n ≤ e :=
    Nat.add_le_add_left (Nat.mul_le_mul_right n hS) _
  refine ⟨K,hK,hbal,he.trans he',hf.trans ?_⟩
  change S.card*n^2 + ((skeletonDifferences C.graph L.graph).card + S.card*n)*n +
    (leeExtraForbiddenTriangles C L.colour).card ≤ b*n^2 + e*n + (leeExtraForbiddenTriangles C L.colour).card
  gcongr

/-- Combine normalized input budgets for the final equality model.
The reassignment budget enters the face estimate once through the
vertices and once through the skeleton. -/
theorem lee_assemble_rounded_model_scaled {q : ℕ} (C : Complex V) (L : LeeBlockLabels V q)
    (c : V → Fin 4) (r : ℕ) (hc : ∀ j, (univ.filter fun u => c u = j).card = q*r)
    (hface : ∀ T ∈ C.faces, (∑ u ∈ T, color (L.colour u)) ≠ 0)
    (ε a b d : ℝ) :
    let n : ℝ := Fintype.card V
    ((skeletonDifferences C.graph L.graph).card : ℝ) ≤ a*ε*n^2 →
    (L.rebalanceCost c r : ℝ) ≤ b*ε*n →
    ((leeExtraForbiddenTriangles C L.colour).card : ℝ) ≤ d*ε*n^3 →
    ∃ K : LeeBlockLabels V q, K.colour = c ∧ K.Balanced r ∧
      ((skeletonDifferences C.graph K.graph).card : ℝ) ≤ (a+b)*ε*n^2 ∧
      ((faceDifferences C K.complex).card : ℝ) ≤ (a+2*b+d)*ε*n^3 := by
  intro n he hb hd
  obtain ⟨K,hK,hbal,hsk,hfaces⟩ := lee_assemble_rounded_model C L c r hc hface
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hcost :
      ((skeletonDifferences C.graph L.graph).card : ℝ) + (L.rebalanceCost c r : ℝ)*n ≤
        (a+b)*ε*n^2 := by
    nlinarith only [he,mul_le_mul_of_nonneg_right hb hn]
  have hsk' :
      ((skeletonDifferences C.graph K.graph).card : ℝ) ≤
        ((skeletonDifferences C.graph L.graph).card : ℝ) + (L.rebalanceCost c r : ℝ)*n := by
    dsimp only [n]
    exact_mod_cast hsk
  have hfaces' :
      ((faceDifferences C K.complex).card : ℝ) ≤ (L.rebalanceCost c r : ℝ)*n^2 +
        (((skeletonDifferences C.graph L.graph).card : ℝ) + (L.rebalanceCost c r : ℝ)*n)*n +
          (leeExtraForbiddenTriangles C L.colour).card := by
    dsimp only [n]
    exact_mod_cast hfaces
  refine ⟨K,hK,hbal,hsk'.trans hcost,?_⟩
  nlinarith only [hfaces',hd,mul_le_mul_of_nonneg_right hb (sq_nonneg n),
    mul_le_mul_of_nonneg_right hcost hn]

end Edits

#print axioms LeeBlockLabels.closed_missing_card
#print axioms LeeBlockLabels.missing_face_card
#print axioms LeeBlockLabels.equality_budget
#print axioms LeeBlockLabels.rebalance
#print axioms lee_model_edit_budget
#print axioms lee_assemble_rounded_model
#print axioms lee_assemble_rounded_model_scaled

end
end DLP.PaperC
