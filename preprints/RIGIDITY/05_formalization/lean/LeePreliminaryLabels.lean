import LeeEqualityAssembly
import ZeroPositiveExtraction

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

/-- The three finite partition constructions on the same trusted set.
Outside it, labels may be extended arbitrarily. -/
structure LeeExtractedPartitions (c : V → Fin 4) (W : Finset V) (q : ℕ) where
  internal : Fin 4 → Finset (Finset V)
  internalDisjoint : ∀ i, (internal i : Set (Finset V)).PairwiseDisjoint id
  internalCover : ∀ i, (internal i).biUnion id = W.filter fun u => c u = i
  internalCount : ∀ i, (internal i).card = q
  partner : Fin 4 → V → Finset V
  partnerValid : ∀ i ≠ 0, ∀ u ∈ W.filter (fun u => c u = 0), partner i u ∈ internal i
  positive : Fin 4 → V → Option ℕ
  positiveValid : ∀ i ≠ 0, validTripartiteLabels (W.filter fun u => c u = i) (positive i) q 0
  positiveComplete : ∀ i ≠ 0, tripartiteRemainder (W.filter fun u => c u = i) (positive i) = ∅

namespace LeeExtractedPartitions

variable {c : V → Fin 4} {W : Finset V} {q : ℕ}

omit [Fintype V] in
private theorem exists_internal_block (D : LeeExtractedPartitions c W q) (i : Fin 4) (u : V)
    (hu : u ∈ W.filter fun v => c v = i) : ∃ B ∈ D.internal i, u ∈ B := by
  rw [← D.internalCover i] at hu
  exact mem_biUnion.mp hu

private def containingBlock (D : LeeExtractedPartitions c W q) (i : Fin 4) (u : V) : Finset V :=
  if h : u ∈ W.filter fun v => c v = i then (D.exists_internal_block i u h).choose else ∅

omit [Fintype V] in
private theorem containingBlock_spec (D : LeeExtractedPartitions c W q) (i : Fin 4) (u : V)
    (hu : u ∈ W.filter fun v => c v = i) :
    D.containingBlock i u ∈ D.internal i ∧ u ∈ D.containingBlock i u := by
  rw [containingBlock,dite_eq_left hu]
  exact (D.exists_internal_block i u hu).choose_spec

omit [Fintype V] in
private theorem containingBlock_eq (D : LeeExtractedPartitions c W q) (i : Fin 4) (u : V)
    (hu : u ∈ W.filter fun v => c v = i) (B : Finset V) (hB : B ∈ D.internal i) (huB : u ∈ B) :
    D.containingBlock i u = B := by
  by_contra hne
  obtain ⟨hmem,hv⟩ := D.containingBlock_spec i u hu
  exact Finset.disjoint_left.mp (D.internalDisjoint i hmem hB hne) hv huB

private def number (D : LeeExtractedPartitions c W q) (hq : 0 < q) (i : Fin 4)
    (B : Finset V) : Fin q :=
  if hB : B ∈ D.internal i then (Finset.equivFinOfCardEq (D.internalCount i)) ⟨B,hB⟩
  else ⟨0,hq⟩

omit [Fintype V] in
private theorem number_eq_iff (D : LeeExtractedPartitions c W q) (hq : 0 < q) (i : Fin 4)
    (A B : Finset V) (hA : A ∈ D.internal i) (hB : B ∈ D.internal i) :
    D.number hq i A = D.number hq i B ↔ A = B := by
  constructor
  · intro he
    rw [number,dite_eq_left hA,number,dite_eq_left hB] at he
    exact congrArg Subtype.val ((Finset.equivFinOfCardEq (D.internalCount i)).injective he)
  · rintro rfl
    rfl

private def positiveNumber (D : LeeExtractedPartitions c W q) (hq : 0 < q) (u : V) : Fin q :=
  let j := (D.positive (c u) u).getD 0
  if hj : j < q then ⟨j,hj⟩ else ⟨0,hq⟩

/-- Keep the positive internal numbering on both sides of each
coupling. Untrusted vertices receive a default label. -/
def preliminary (D : LeeExtractedPartitions c W q) (hq : 0 < q) : LeeBlockLabels V q :=
  ⟨c,
    fun u => D.number hq (c u) (D.containingBlock (c u) u),
    fun i u => D.number hq i (D.partner i u),
    D.positiveNumber hq⟩

omit [Fintype V] in
private theorem positive_spec (D : LeeExtractedPartitions c W q) (hq : 0 < q) (i : Fin 4)
    (hi : i ≠ 0) (u : V) (hu : u ∈ W.filter fun v => c v = i) :
    D.positive i u = some ((D.preliminary hq).positive u).val := by
  have hc := (mem_filter.mp hu).2
  cases hfu : D.positive i u with
  | none =>
    have hm : u ∈ tripartiteRemainder (W.filter fun v => c v = i) (D.positive i) :=
      mem_filter.mpr ⟨hu,hfu⟩
    exact (notMem_empty u (D.positiveComplete i hi ▸ hm)).elim
  | some j =>
    have hj := (D.positiveValid i hi).1 u hu j hfu
    simp [preliminary,positiveNumber,hc,hfu,hj]

omit [Fintype V] in
/-- In one color, equal labels are exactly membership in a common
block of the original unnumbered partition. -/
theorem preliminary_internal_iff (D : LeeExtractedPartitions c W q) (hq : 0 < q) (i : Fin 4)
    (u v : V) (hu : u ∈ W.filter fun x => c x = i) (hv : v ∈ W.filter fun x => c x = i) :
    (D.preliminary hq).internal u = (D.preliminary hq).internal v ↔
      ∃ B ∈ D.internal i, u ∈ B ∧ v ∈ B := by
  obtain ⟨hBu,huB⟩ := D.containingBlock_spec i u hu
  obtain ⟨hBv,hvB⟩ := D.containingBlock_spec i v hv
  have he : ((D.preliminary hq).internal u = (D.preliminary hq).internal v) ↔
      D.containingBlock i u = D.containingBlock i v := by
    simpa only [preliminary,(mem_filter.mp hu).2,(mem_filter.mp hv).2] using
      D.number_eq_iff hq i _ _ hBu hBv
  rw [he]
  constructor
  · intro h
    exact ⟨_,hBu,huB,by simpa only [h] using hvB⟩
  · rintro ⟨B,hB,h₁,h₂⟩
    rw [D.containingBlock_eq i u hu B hB h₁, D.containingBlock_eq i v hv B hB h₂]

omit [Fintype V] in
/-- A zero vertex has the number of its selected positive block. -/
theorem preliminary_partner_iff (D : LeeExtractedPartitions c W q) (hq : 0 < q)
    (i : Fin 4) (hi : i ≠ 0) (u v : V)
    (hu : u ∈ W.filter fun x => c x = 0) (hv : v ∈ W.filter fun x => c x = i) :
    (D.preliminary hq).partner i u = (D.preliminary hq).internal v ↔ v ∈ D.partner i u := by
  have hp := D.partnerValid i hi u hu
  obtain ⟨hBv,hvB⟩ := D.containingBlock_spec i v hv
  have he : ((D.preliminary hq).partner i u = (D.preliminary hq).internal v) ↔
      D.partner i u = D.containingBlock i v := by
    simpa only [preliminary,(mem_filter.mp hv).2] using D.number_eq_iff hq i _ _ hp hBv
  rw [he]
  constructor
  · intro h
    exact h.symm ▸ hvB
  · intro h
    exact (D.containingBlock_eq i v hv _ hp h).symm

omit [Fintype V] in
theorem preliminary_positive_iff (D : LeeExtractedPartitions c W q) (hq : 0 < q)
    (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (u v : V)
    (hu : u ∈ W.filter fun x => c x = i) (hv : v ∈ W.filter fun x => c x = j) :
    (D.preliminary hq).positive u = (D.preliminary hq).positive v ↔
      ∃ k, D.positive i u = some k ∧ D.positive j v = some k := by
  rw [D.positive_spec hq i hi u hu,D.positive_spec hq j hj v hv]
  constructor
  · intro h
    exact ⟨_,rfl,congrArg (fun z : Fin q => some z.val) h.symm⟩
  · rintro ⟨k,h₁,h₂⟩
    exact Fin.ext ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)

private theorem mem_internal_edits (G : SimpleGraph V) (X : Finset V)
    (P : Finset (Finset V)) (u v : V) (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) :
    s(u,v) ∈ extractedBlockEdits G X ∅ P ↔
      ¬(G.Adj u v ↔ ∃ B ∈ P, u ∈ B ∧ v ∈ B) := by
  have hold : s(u,v) ∈ presentTripleEdges G X ↔ G.Adj u v := by
    simp [mem_presentTripleEdges, mem_triEdges,hu,hv,hne]
  have hnew : s(u,v) ∈ P.biUnion triEdges ∪ presentTripleEdges G ∅ ↔
      ∃ B ∈ P, u ∈ B ∧ v ∈ B := by
    simp [mem_biUnion,mem_presentTripleEdges,mem_triEdges,hne]
  unfold extractedBlockEdits
  change s(u,v) ∈ ((presentTripleEdges G X \ (P.biUnion triEdges ∪ presentTripleEdges G ∅)) ∪
    ((P.biUnion triEdges ∪ presentTripleEdges G ∅) \ presentTripleEdges G X)) ↔ _
  simp only [mem_union,mem_sdiff,hold,hnew]
  by_cases h₁ : G.Adj u v <;> by_cases h₂ : ∃ B ∈ P, u ∈ B ∧ v ∈ B <;> simp [h₁,h₂]

private theorem flip_iff (G : SimpleGraph V) (L : LeeBlockLabels V q) (u v : V) (hne : u ≠ v) :
    ({u,v} : Finset V) ∈ skeletonDifferences G L.graph ↔
      ¬(Gᶜ.Adj u v ↔ L.side u (L.colour v) = L.side v (L.colour u)) := by
  simp only [mem_skeletonDifferences_pair G L.graph u v hne,L.adj_iff,compl_adj]
  tauto

/-- The three extraction costs and the cost of extending the labels
beyond the trusted set. -/
def extractionEditBudget (D : LeeExtractedPartitions c W q) (G : SimpleGraph V) : ℕ :=
  let X (i : Fin 4) := W.filter fun u => c u = i
  let I := ∑ i : Fin 4, (extractedBlockEdits Gᶜ (X i) ∅ (D.internal i)).card
  let B := ∑ i ∈ (univ : Finset (Fin 4)).filter (fun i => i ≠ 0),
    (bipartiteRowEdits Gᶜ (X 0) (X i) (D.partner i)).card
  let T := tripartiteEditCount Gᶜ (X 1) (X 2) (X 3)
    (D.positive 1) (D.positive 2) (D.positive 3)
  I + B + T + ((univ : Finset V) \ W).card * Fintype.card V

set_option maxHeartbeats 2100000 in
/-- Every preliminary edge error on the trusted set is already charged
to an internal, coupled or tripartite edit. Outside the trusted set a
vertex is charged at most once for each possible partner. -/
theorem preliminary_skeleton_budget (D : LeeExtractedPartitions c W q) (hq : 0 < q)
    (G : SimpleGraph V) :
    let X (i : Fin 4) := W.filter fun u => c u = i
    let I := ∑ i : Fin 4, (extractedBlockEdits Gᶜ (X i) ∅ (D.internal i)).card
    let B := ∑ i ∈ (univ : Finset (Fin 4)).filter (fun i => i ≠ 0),
      (bipartiteRowEdits Gᶜ (X 0) (X i) (D.partner i)).card
    let T := tripartiteEditCount Gᶜ (X 1) (X 2) (X 3)
      (D.positive 1) (D.positive 2) (D.positive 3)
    (skeletonDifferences G (D.preliminary hq).graph).card ≤
      I + B + T + ((univ : Finset V) \ W).card * Fintype.card V := by
  intro X I B T
  let L := D.preliminary hq
  let U₀ := (univ : Finset (Fin 4)).biUnion fun i => extractedBlockEdits Gᶜ (X i) ∅ (D.internal i)
  let U₁ := ((univ : Finset (Fin 4)).filter fun i => i ≠ 0).biUnion
    fun i => bipartiteRowEdits Gᶜ (X 0) (X i) (D.partner i)
  let E (i j : Fin 4) :=
    (tripartitePairEdits Gᶜ (X i) (X j) (D.positive i) (D.positive j)).image
      fun p => ({p.1,p.2} : Finset V)
  let S := (univ : Finset V) \ W
  let E₀ := U₀.image Sym2.toFinset
  let E₁ := U₁.image Sym2.toFinset
  let E₂ := E 1 2 ∪ E 1 3 ∪ E 2 3
  let E₃ := image₂ (fun u v : V => ({u,v} : Finset V)) S univ
  have hx (u : V) (hu : u ∈ W) (i : Fin 4) (hc : c u = i) : u ∈ X i :=
    mem_filter.mpr ⟨hu,hc⟩
  have hrev (u v : V) (h : ({u,v} : Finset V) ∈ skeletonDifferences G L.graph) :
      ({v,u} : Finset V) ∈ skeletonDifferences G L.graph := by simpa only [pair_comm v u] using h
  have hcoupled (i : Fin 4) (hi : i ≠ 0) (u v : V) (hu : u ∈ X 0) (hv : v ∈ X i)
      (hne : u ≠ v) (hed : ({u,v} : Finset V) ∈ skeletonDifferences G L.graph) :
      ({u,v} : Finset V) ∈ E₁ := by
    have hcu := (mem_filter.mp hu).2
    have hcv := (mem_filter.mp hv).2
    have h0 : Disjoint (X 0) (X i) := Finset.disjoint_left.mpr fun _ hu hv =>
      hi ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hu).2)
    have hf := (flip_iff G L u v hne).mp hed
    change ¬(Gᶜ.Adj u v ↔ L.side u (c v) = L.side v (c u)) at hf
    have hneq : (0 : Fin 4) ≠ i := Ne.symm hi
    simp only [LeeBlockLabels.side, show L.colour = c by rfl, hcu,hcv,hneq,hi,
      ite_true,ite_false] at hf
    have hp := D.preliminary_partner_iff hq i hi u v hu hv
    change (L.partner i u = L.internal v ↔ v ∈ D.partner i u) at hp
    rw [hp] at hf
    have hmem := (mem_bipartiteRowEdits Gᶜ (X 0) (X i) (D.partner i) h0 hu hv).mpr (by tauto)
    exact mem_image.mpr ⟨s(u,v),mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hmem⟩,
      Sym2.toFinset_mk_eq⟩
  have htrip (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (u v : V)
      (hu : u ∈ X i) (hv : v ∈ X j) (hne : u ≠ v)
      (hed : ({u,v} : Finset V) ∈ skeletonDifferences G L.graph) : ({u,v} : Finset V) ∈ E i j := by
    have hcu := (mem_filter.mp hu).2
    have hcv := (mem_filter.mp hv).2
    have hf := (flip_iff G L u v hne).mp hed
    change ¬(Gᶜ.Adj u v ↔ L.side u (c v) = L.side v (c u)) at hf
    simp only [LeeBlockLabels.side, show L.colour = c by rfl, hcu,hcv,
      ite_eq_right hij,ite_eq_right (Ne.symm hij),ite_eq_right hi,ite_eq_right hj] at hf
    have hp := D.preliminary_positive_iff hq i j hi hj u v hu hv
    change (L.positive u = L.positive v ↔ _) at hp
    rw [hp] at hf
    have hmem := (mem_completed_tripartite_edits Gᶜ (X i) (X j) (D.positive i) (D.positive j)
      (D.positiveComplete i hi) u v hu hv).mpr (by tauto)
    exact mem_image.mpr ⟨(u,v),hmem,rfl⟩
  have hcover : skeletonDifferences G L.graph ⊆ E₀ ∪ E₁ ∪ E₂ ∪ E₃ := by
    intro P hP
    have hcard := (mem_powersetCard.mp (mem_filter.mp hP).1).2
    obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp hcard
    by_cases hu : u ∈ W
    · by_cases hv : v ∈ W
      · apply mem_union_left
        let i := c u
        let j := c v
        have hui : u ∈ X i := hx u hu i rfl
        have hvj : v ∈ X j := hx v hv j rfl
        by_cases hij : i = j
        · apply mem_union_left
          apply mem_union_left
          have hf := (flip_iff G L u v hne).mp hP
          change ¬(Gᶜ.Adj u v ↔ L.side u j = L.side v i) at hf
          simp only [LeeBlockLabels.side, show L.colour u = i by rfl, show L.colour v = j by rfl,
            ite_eq_left hij,ite_eq_left hij.symm] at hf
          have hp := D.preliminary_internal_iff hq i u v hui (hij.symm ▸ hvj)
          change (L.internal u = L.internal v ↔ _) at hp
          rw [hp] at hf
          exact mem_image.mpr ⟨s(u,v),mem_biUnion.mpr
            ⟨i,mem_univ _,(mem_internal_edits Gᶜ (X i) (D.internal i) u v hui (hij.symm ▸ hvj) hne).mpr hf⟩,
            Sym2.toFinset_mk_eq⟩
        by_cases hi : i = 0
        · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
          exact mem_union_left _ (mem_union_right _ (hcoupled j hj u v (hi ▸ hui) hvj hne hP))
        by_cases hj : j = 0
        · have hh := hcoupled i hi v u (hj ▸ hvj) hui hne.symm (hrev _ _ hP)
          exact mem_union_left _ (mem_union_right _ (by simpa only [pair_comm v u] using hh))
        apply mem_union_right
        have pairs : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
            (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) ∨
            (j = 1 ∧ i = 2) ∨ (j = 1 ∧ i = 3) ∨ (j = 2 ∧ i = 3) := by decide
        have hab := htrip i j hi hj hij u v hui hvj hne hP
        have hba := htrip j i hj hi (Ne.symm hij) v u hvj hui hne.symm (hrev _ _ hP)
        change ({u,v} : Finset V) ∈ E 1 2 ∪ E 1 3 ∪ E 2 3
        rcases pairs i j hi hj hij with h | h | h | h | h | h
        · exact mem_union_left _ (mem_union_left _ (h.1 ▸ h.2 ▸ hab))
        · exact mem_union_left _ (mem_union_right _ (h.1 ▸ h.2 ▸ hab))
        · exact mem_union_right _ (h.1 ▸ h.2 ▸ hab)
        · exact mem_union_left _ (mem_union_left _ (by
            simpa only [h.1,h.2,pair_comm v u] using hba))
        · exact mem_union_left _ (mem_union_right _ (by
            simpa only [h.1,h.2,pair_comm v u] using hba))
        · exact mem_union_right _ (by simpa only [h.1,h.2,pair_comm v u] using hba)
      · exact mem_union_right _ (mem_image₂.mpr
          ⟨v,mem_sdiff.mpr ⟨mem_univ _,hv⟩,u,mem_univ _,pair_comm v u⟩)
    · exact mem_union_right _ (mem_image₂.mpr ⟨u,mem_sdiff.mpr ⟨mem_univ _,hu⟩,v,mem_univ _,rfl⟩)
  have hI : E₀.card ≤ I := (card_image_le).trans card_biUnion_le
  have hB : E₁.card ≤ B := (card_image_le).trans card_biUnion_le
  have hT : E₂.card ≤ T := by
    calc
      E₂.card ≤ (E 1 2).card + (E 1 3).card + (E 2 3).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ T := Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) card_image_le
  have hS : E₃.card ≤ S.card * Fintype.card V := by
    simpa only [card_univ] using card_image₂_le (fun u v : V => ({u,v} : Finset V)) S univ
  exact (card_le_card hcover).trans (calc
    _ ≤ E₀.card + E₁.card + E₂.card + E₃.card :=
      (card_union_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hI hB) hT) hS)

end LeeExtractedPartitions

private def vertexInclusion (U : Finset V) : (↥U) ↪ V :=
  ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype V] in
private theorem isNClique_induced (G : SimpleGraph V) (U : Finset V) (n : ℕ)
    (F : Finset (↥U)) :
    (G.induce (U : Set V)).IsNClique n F ↔ G.IsNClique n (F.map (vertexInclusion U)) := by
  simp only [isNClique_iff,card_map]
  constructor
  · intro h
    refine ⟨?_,h.2⟩
    intro u hu v hv hne
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    exact h.1 hx hy (fun he => hne (congrArg (vertexInclusion U) he))
  · intro h
    refine ⟨?_,h.2⟩
    intro u hu v hv hne
    exact h.1 (mem_map_of_mem _ hu) (mem_map_of_mem _ hv)
      (fun he => hne ((vertexInclusion U).injective he))

/-- Induce the skeleton on the rounded set and retain exactly the
original faces carried by its vertices. -/
def complexOnVertices (C : Complex V) (U : Finset V) : Complex (↥U) :=
  let G := C.graph.induce (U : Set V)
  ⟨G,(G.cliqueFinset 3).filter fun T => T.map (vertexInclusion U) ∈ C.faces,
    fun _ h => mem_cliqueFinset_iff.mp (mem_filter.mp h).1⟩

omit [Fintype V] in
theorem mem_complexOnVertices (C : Complex V) (U : Finset V) (T : Finset (↥U)) :
    T ∈ (complexOnVertices C U).faces ↔ T.map (vertexInclusion U) ∈ C.faces := by
  simp only [complexOnVertices,mem_filter,mem_cliqueFinset_iff]
  exact and_iff_right_of_imp fun h => (isNClique_induced C.graph U 3 T).mpr (C.face_valid _ h)

def LeeBlockLabels.onVertices {q : ℕ} (L : LeeBlockLabels V q) (U : Finset V) :
    LeeBlockLabels (↥U) q :=
  ⟨fun u => L.colour u.val,fun u => L.internal u.val,
    fun i u => L.partner i u.val,fun u => L.positive u.val⟩

private theorem skeletonDifference_card (G H : SimpleGraph V) (F : Finset V)
    (hF : F ∈ skeletonDifferences G H) : F.card = 2 :=
  (mem_powersetCard.mp (mem_filter.mp hF).1).2

/-- Restricting to a retained vertex type creates no preliminary
skeleton edits. -/
theorem skeleton_budget_onVertices {q : ℕ} (C : Complex V) (L : LeeBlockLabels V q) (U : Finset V) :
    (skeletonDifferences (complexOnVertices C U).graph (L.onVertices U).graph).card ≤
      (skeletonDifferences C.graph L.graph).card := by
  let _ : DecidableEq (↥U) := fun a b => Classical.propDecidable (a = b)
  refine card_le_card_of_injOn (fun F => F.map (vertexInclusion U)) ?_ (Finset.map_injective _).injOn
  intro F hF
  change F ∈ skeletonDifferences (complexOnVertices C U).graph (L.onVertices U).graph at hF
  have hc := skeletonDifference_card _ _ _ hF
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp hc
  change ({u,v} : Finset (↥U)).map (vertexInclusion U) ∈ skeletonDifferences C.graph L.graph
  rw [map_insert,map_singleton, mem_skeletonDifferences_pair _ _ _ _ ((vertexInclusion U).injective.ne hne)]
  exact (mem_skeletonDifferences_pair _ _ _ _ hne).mp hF

private theorem extraForbidden_spec (C : Complex V) (c : V → Fin 4) (T : Finset V) :
    T ∈ leeExtraForbiddenTriangles C c ↔ C.graph.IsNClique 3 T ∧
      T ∉ C.faces ∧ (∑ u ∈ T, SlackTransfer.LeeFamily.color (c u)) ≠ 0 := by
  simp only [leeExtraForbiddenTriangles,mem_filter,mem_cliqueFinset_iff]

/-- The retained complex inherits the old color admissibility and
its forbidden Lee triangles inject into the original family. -/
theorem lee_faces_onVertices (C : Complex V) (c : V → Fin 4) (U : Finset V)
    (hface : ∀ T ∈ C.faces, (∑ u ∈ T, SlackTransfer.LeeFamily.color (c u)) ≠ 0) :
    (∀ T ∈ (complexOnVertices C U).faces,
        (∑ u ∈ T, SlackTransfer.LeeFamily.color (c u.val)) ≠ 0) ∧
    (leeExtraForbiddenTriangles (complexOnVertices C U) (fun u => c u.val)).card ≤
      (leeExtraForbiddenTriangles C c).card := by
  constructor
  · intro T hT
    have hf := hface _ ((mem_complexOnVertices C U T).mp hT)
    simpa only [sum_map,vertexInclusion,Function.Embedding.coeFn_mk] using hf
  · let _ : DecidableEq (↥U) := fun a b => Classical.propDecidable (a = b)
    refine card_le_card_of_injOn (fun F => F.map (vertexInclusion U)) ?_ (Finset.map_injective _).injOn
    intro T hT
    change T ∈ leeExtraForbiddenTriangles (complexOnVertices C U) (fun u => c u.val) at hT
    obtain ⟨hg,hn,hs⟩ := (extraForbidden_spec _ _ _).mp hT
    refine (extraForbidden_spec _ _ _).mpr ⟨(isNClique_induced C.graph U 3 T).mp hg,
      fun h => hn ((mem_complexOnVertices C U T).mpr h),?_⟩
    simpa only [sum_map,vertexInclusion,Function.Embedding.coeFn_mk] using hs

/-- Assemble on the rounded set using the preliminary labeling supplied
by the extracted partitions on the original vertex type. The original
preliminary skeleton and forbidden-face budgets still suffice. -/
theorem lee_rounded_assembly_from_partitions {c : V → Fin 4} {W : Finset V} {q : ℕ}
    (D : LeeExtractedPartitions c W q) (hq : 0 < q) (C : Complex V) (U : Finset V)
    (c' : (↥U) → Fin 4) (r : ℕ)
    (hcounts : ∀ i, (univ.filter fun u => c' u = i).card = q*r)
    (hface : ∀ T ∈ C.faces, (∑ u ∈ T, SlackTransfer.LeeFamily.color (c u)) ≠ 0) :
    let n := U.card
    let b := ((D.preliminary hq).onVertices U).rebalanceCost c' r
    let e := D.extractionEditBudget C.graph + b*n
    ∃ K : LeeBlockLabels (↥U) q, K.colour = c' ∧ K.Balanced r ∧
      (skeletonDifferences (complexOnVertices C U).graph K.graph).card ≤ e ∧
      (faceDifferences (complexOnVertices C U) K.complex).card ≤
        b*n^2 + e*n + (leeExtraForbiddenTriangles C c).card := by
  intro n b e
  have hp := (skeleton_budget_onVertices C (D.preliminary hq) U).trans (D.preliminary_skeleton_budget hq C.graph)
  obtain ⟨hf,hfcount⟩ := lee_faces_onVertices C c U hface
  obtain ⟨K,hK,hbal,he,hf'⟩ := lee_assemble_rounded_model
    (complexOnVertices C U) ((D.preliminary hq).onVertices U) c' r hcounts hf
  simp only [Fintype.card_coe] at he hf'
  have hs :
      (skeletonDifferences (complexOnVertices C U).graph ((D.preliminary hq).onVertices U).graph).card
        + b*n ≤ e := Nat.add_le_add_right hp _
  refine ⟨K,hK,hbal,he.trans hs,hf'.trans ?_⟩
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right n hs) _) hfcount

#print axioms LeeExtractedPartitions.preliminary_internal_iff
#print axioms LeeExtractedPartitions.preliminary_partner_iff
#print axioms LeeExtractedPartitions.preliminary_positive_iff
#print axioms LeeExtractedPartitions.preliminary_skeleton_budget
#print axioms skeleton_budget_onVertices
#print axioms lee_faces_onVertices
#print axioms lee_rounded_assembly_from_partitions

end
end DLP.PaperC
