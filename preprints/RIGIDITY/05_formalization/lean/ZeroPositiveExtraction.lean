import ZeroPositiveBlocks
import ZeroClassReassembly

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

local instance (priority := 10000) extractionClassicalAdj (G : SimpleGraph V) (u v : V) :
    Decidable (G.Adj u v) := Classical.propDecidable _

private theorem mem_crossing (G : SimpleGraph V) (B T : Finset V) (v w : V) :
    s(v,w) ∈ edgesBetween G B T ↔
      G.Adj v w ∧ ((v ∈ B ∧ w ∈ T) ∨ (w ∈ B ∧ v ∈ T)) := by
  unfold edgesBetween
  rw [mem_filter, mem_edgeFinset, G.mem_edgeSet]
  constructor
  · rintro ⟨h, a, ha, b, hb, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨h, Or.inl ⟨ha,hb⟩⟩
    · exact ⟨h, Or.inr ⟨ha,hb⟩⟩
  · rintro ⟨h, ⟨hv,hw⟩ | ⟨hw,hv⟩⟩
    · exact ⟨h, v, hv, w, hw, rfl⟩
    · exact ⟨h, w, hw, v, hv, Sym2.eq_swap⟩

private theorem crossing_subset_current_edits (G : SimpleGraph V) (W R : Finset V)
    (blocks : Finset (Finset V)) (hres : Disjoint (blocks.biUnion id) R)
    (hcover : blocks.biUnion id ∪ R = W) :
    edgesBetween G (blocks.biUnion id) R ⊆ extractedBlockEdits G W R blocks := by
  intro e he
  obtain ⟨hg, v, hv, w, hw, rfl⟩ := mem_filter.mp he
  have hvW : v ∈ W := hcover ▸ mem_union_left R hv
  have hwW : w ∈ W := hcover ▸ mem_union_right (blocks.biUnion id) hw
  have hne := (G.mem_edgeSet.mp (mem_edgeFinset.mp hg)).ne
  let A := presentTripleEdges G W
  let B := blocks.biUnion triEdges ∪ presentTripleEdges G R
  change s(v,w) ∈ (A \ B) ∪ (B \ A)
  apply mem_union_left
  refine mem_sdiff.mpr ⟨(mem_presentTripleEdges G W).mpr
    ⟨mem_triEdges.mpr ⟨hvW, hwW, hne⟩, hg⟩, ?_⟩
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨S, hS, hs⟩ := mem_biUnion.mp h
    exact Finset.disjoint_left.mp hres
      (mem_biUnion.mpr ⟨S, hS, (mem_triEdges.mp hs).2.1⟩) hw
  · exact Finset.disjoint_left.mp hres hv
      (mem_triEdges.mp ((mem_presentTripleEdges G R).mp h).1).1

private theorem add_positive_pivot_edits (G : SimpleGraph V) (W R : Finset V)
    (u : V) (blocks : Finset (Finset V)) :
    let B := neighborhoodIn G R u
    extractedBlockEdits G W (R \ B) (insert B blocks) ⊆
      extractedBlockEdits G W R blocks ∪ positivePivotEdits G R u := by
  intro B
  let T := R \ B
  let E := presentTripleEdges G W
  let P := blocks.biUnion triEdges
  let X := presentTripleEdges G R
  let Y := triEdges B ∪ presentTripleEdges G T
  have hB : B ⊆ R := filter_subset _ _
  have hlocal : (X \ Y) ∪ (Y \ X) ⊆ positivePivotEdits G R u := by
    intro e he
    induction e using Sym2.ind with
    | _ v w =>
      change s(v,w) ∈ (triEdges B \ G.edgeFinset) ∪ edgesBetween G B (R \ B)
      rcases mem_union.mp he with hold | hnew
      · obtain ⟨heR, hY⟩ := mem_sdiff.mp hold
        obtain ⟨heR, hg⟩ := (mem_presentTripleEdges G R).mp heR
        obtain ⟨hvR, hwR, hne⟩ := mem_triEdges.mp heR
        have adj := G.mem_edgeSet.mp (mem_edgeFinset.mp hg)
        by_cases hvB : v ∈ B
        · have hwB : w ∉ B := fun hw =>
            hY (mem_union_left _ (mem_triEdges.mpr ⟨hvB, hw, hne⟩))
          exact mem_union_right _ ((mem_crossing G B (R \ B) v w).mpr
            ⟨adj, Or.inl ⟨hvB, mem_sdiff.mpr ⟨hwR, hwB⟩⟩⟩)
        · have hvT : v ∈ T := mem_sdiff.mpr ⟨hvR, hvB⟩
          have hwB : w ∈ B := by
            by_contra hn
            exact hY (mem_union_right _ ((mem_presentTripleEdges G T).mpr
              ⟨mem_triEdges.mpr ⟨hvT, mem_sdiff.mpr ⟨hwR, hn⟩, hne⟩, hg⟩))
          exact mem_union_right _ ((mem_crossing G B (R \ B) v w).mpr ⟨adj, Or.inr ⟨hwB, hvT⟩⟩)
      · obtain ⟨hY, hX⟩ := mem_sdiff.mp hnew
        rcases mem_union.mp hY with h | h
        · obtain ⟨hvB, hwB, hne⟩ := mem_triEdges.mp h
          exact mem_union_left _ (mem_sdiff.mpr ⟨h, fun hg =>
            hX ((mem_presentTripleEdges G R).mpr
              ⟨mem_triEdges.mpr ⟨hB hvB, hB hwB, hne⟩, hg⟩)⟩)
        · obtain ⟨ht, hg⟩ := (mem_presentTripleEdges G T).mp h
          obtain ⟨hvT, hwT, hne⟩ := mem_triEdges.mp ht
          exact False.elim (hX ((mem_presentTripleEdges G R).mpr
            ⟨mem_triEdges.mpr ⟨sdiff_subset hvT, sdiff_subset hwT, hne⟩, hg⟩))
  intro e he
  have hf : (insert B blocks).biUnion triEdges ∪ presentTripleEdges G T = P ∪ Y := by
    rw [biUnion_insert]
    change (triEdges B ∪ P) ∪ presentTripleEdges G T = P ∪ (triEdges B ∪ presentTripleEdges G T)
    rw [union_assoc, union_left_comm]
  change e ∈
    (E \ ((insert B blocks).biUnion triEdges ∪ presentTripleEdges G T)) ∪
      (((insert B blocks).biUnion triEdges ∪ presentTripleEdges G T) \ E) at he
  rw [hf] at he
  change e ∈ ((E \ (P ∪ X)) ∪ ((P ∪ X) \ E)) ∪ positivePivotEdits G R u
  have hlocal' : e ∈ (X \ Y) ∪ (Y \ X) → e ∈ positivePivotEdits G R u := fun h => hlocal h
  simp only [mem_union, mem_sdiff] at he hlocal' ⊢
  tauto

set_option maxHeartbeats 800000 in
/-- Iterate the positive pivot while its strict crossing criterion holds.
The stopping inequality uses the same edit budget as the extracted blocks. -/
theorem capped_positive_extraction (C : Complex V) (c : V → Fin 4) (i : Fin 4)
    (hi : i ≠ 0) (U W : Finset V) (hU : U.Nonempty)
    (hzero : ∀ u ∈ U, c u = 0) (hpos : ∀ v ∈ W, c v = i)
    (d m g L : ℕ) (hm : 0 < m)
    (hcol : ∀ v ∈ W, d ≤ (neighborhoodIn C.graphᶜ U v).card)
    (hrow : ∀ u ∈ U, m + g ≤ (neighborhoodIn C.graphᶜ W u).card)
    (hbad : ∀ u ∈ U, (rootedLeeViolations C c u).card ≤ L) :
    ∃ (blocks : Finset (Finset V)) (R : Finset V),
      (blocks : Set (Finset V)).PairwiseDisjoint id ∧
      Disjoint (blocks.biUnion id) R ∧ blocks.biUnion id ∪ R = W ∧
      (∀ B ∈ blocks, m ≤ B.card) ∧ blocks.card * m ≤ W.card ∧
      (extractedBlockEdits C.graphᶜ W R blocks).card ≤ blocks.card * L ∧
      d * R.card * g ≤ U.card * (L + blocks.card * L) := by
  let F := C.graphᶜ
  suffices step : ∀ (R : Finset V) (blocks : Finset (Finset V)),
      (blocks : Set (Finset V)).PairwiseDisjoint id →
      Disjoint (blocks.biUnion id) R → blocks.biUnion id ∪ R = W →
      (∀ B ∈ blocks, m ≤ B.card) → blocks.card * m + R.card ≤ W.card →
      (extractedBlockEdits F W R blocks).card ≤ blocks.card * L →
      ∃ (blocks : Finset (Finset V)) (R : Finset V),
        (blocks : Set (Finset V)).PairwiseDisjoint id ∧
        Disjoint (blocks.biUnion id) R ∧ blocks.biUnion id ∪ R = W ∧
        (∀ B ∈ blocks, m ≤ B.card) ∧ blocks.card * m ≤ W.card ∧
        (extractedBlockEdits F W R blocks).card ≤ blocks.card * L ∧
        d * R.card * g ≤ U.card * (L + blocks.card * L) by
    apply step W ∅ (by simp) (by simp) (by simp) (by simp) (by simp)
    let A := presentTripleEdges F W
    let T := (∅ : Finset (Finset V)).biUnion triEdges ∪ A
    change ((A \ T) ∪ (T \ A)).card ≤ (∅ : Finset (Finset V)).card * L
    simp [T]
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro blocks hpair hres hcover hsize hcount hedit
    let P := blocks.biUnion id
    have hcross := (card_le_card (crossing_subset_current_edits F W R blocks hres hcover)).trans hedit
    by_cases hgo : U.card * (L + (edgesBetween F P R).card) < d * R.card * g
    · have hRW : R ⊆ W := hcover ▸ subset_union_right
      obtain ⟨u, hu, hBu, he⟩ := exists_positive_pivot_of_crossing_budget C c i hi U P R hU
        hzero (by simpa [P, hcover] using hpos) hres d m g L
        (fun v hv => hcol v (hRW hv)) (by simpa [P, hcover] using hrow) hbad hgo
      let B := neighborhoodIn F R u
      let T := R \ B
      have hBR : B ⊆ R := filter_subset _ _
      have hBT : Disjoint B T := Finset.disjoint_left.mpr (fun _ hb ht => (mem_sdiff.mp ht).2 hb)
      have hBP : Disjoint B P := hres.symm.mono_left hBR
      obtain ⟨v, hv⟩ := card_pos.mp (Nat.lt_of_lt_of_le hm hBu)
      have hlt : T ⊂ R := Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset, fun eq => (mem_sdiff.mp (eq.symm ▸ hBR hv)).2 hv⟩
      have hnew : B ∉ blocks := fun hb =>
        Finset.disjoint_left.mp hBP hv (mem_biUnion.mpr ⟨B, hb, hv⟩)
      have hsub (S : Finset V) (hS : S ∈ blocks) : S ⊆ P :=
        fun _ hs => mem_biUnion.mpr ⟨S, hS, hs⟩
      apply ih T hlt (insert B blocks)
      · intro S hS Q hQ hne
        rcases mem_insert.mp hS with rfl | hS <;> rcases mem_insert.mp hQ with rfl | hQ
        · exact (hne rfl).elim
        · exact hBP.mono_right (hsub Q hQ)
        · exact hBP.symm.mono_left (hsub S hS)
        · exact hpair hS hQ hne
      · rw [biUnion_insert, disjoint_union_left]
        exact ⟨hBT, hres.mono_right sdiff_subset⟩
      · rw [biUnion_insert, union_assoc, union_left_comm]
        change blocks.biUnion id ∪ (B ∪ (R \ B)) = W
        rw [union_sdiff_of_subset hBR, hcover]
      · intro S hS
        rcases mem_insert.mp hS with rfl | hS
        · exact hBu
        · exact hsize S hS
      · rw [card_insert_of_notMem hnew, Nat.add_mul, one_mul]
        have hc := card_sdiff_add_card_eq_card hBR
        change m ≤ B.card at hBu
        change T.card + B.card = R.card at hc
        omega
      · rw [card_insert_of_notMem hnew, Nat.add_mul, one_mul]
        exact ((card_le_card (add_positive_pivot_edits F W R u blocks)).trans
          (card_union_le _ _)).trans (Nat.add_le_add hedit he)
    · exact ⟨blocks, R, hpair, hres, hcover, hsize, (Nat.le_add_right _ _).trans hcount,
        hedit, (le_of_not_gt hgo).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hcross L))⟩

/-- Restore the remainder of the positive class. This preserves the
extracted block count and charges only pairs incident with that remainder. -/
theorem positive_internal_partition (C : Complex V) (c : V → Fin 4) (i : Fin 4)
    (hi : i ≠ 0) (U W : Finset V) (hU : U.Nonempty)
    (hzero : ∀ u ∈ U, c u = 0) (hpos : ∀ v ∈ W, c v = i)
    (d m g L : ℕ) (hm : 0 < m)
    (hcol : ∀ v ∈ W, d ≤ (neighborhoodIn C.graphᶜ U v).card)
    (hrow : ∀ u ∈ U, m + g ≤ (neighborhoodIn C.graphᶜ W u).card)
    (hbad : ∀ u ∈ U, (rootedLeeViolations C c u).card ≤ L)
    (hstart : U.card * L < d * W.card * g) :
    ∃ (blocks : Finset (Finset V)) (k : ℕ),
      blocks.Nonempty ∧ (blocks : Set (Finset V)).PairwiseDisjoint id ∧
      blocks.biUnion id = W ∧ (∀ B ∈ blocks, m ≤ B.card) ∧ blocks.card * m ≤ W.card ∧
      d * k * g ≤ U.card * (L + blocks.card * L) ∧
      (extractedBlockEdits C.graphᶜ W ∅ blocks).card ≤ blocks.card * L + W.card * k := by
  obtain ⟨blocks, R, hpair, hres, hcover, hsize, hcount, hedit, hstop⟩ :=
    capped_positive_extraction C c i hi U W hU hzero hpos d m g L hm hcol hrow hbad
  have hnon : blocks.Nonempty := by
    by_contra h
    have hempty := not_nonempty_iff_eq_empty.mp h
    have hRW : R = W := by simpa [hempty] using hcover
    exact (not_le_of_gt hstart) (by simpa [hempty, hRW] using hstop)
  obtain ⟨final, hfdis, hfcover, hfcount, hfsize, hfedit⟩ :=
    reassemble_extracted_blocks C.graphᶜ W W R Subset.rfl blocks hpair hres hcover hnon m hsize
  have hfnon : final.Nonempty := card_pos.mp (by rw [hfcount]; exact card_pos.mpr hnon)
  refine ⟨final, R.card, hfnon, hfdis, hfcover, hfsize, ?_, ?_, ?_⟩
  · rwa [hfcount]
  · rwa [hfcount]
  · rw [hfcount]
    have h : (extractedBlockEdits C.graphᶜ W ∅ final).card ≤
        (extractedBlockEdits C.graphᶜ W R blocks).card + W.card * R.card := by
      simpa using hfedit
    exact h.trans (Nat.add_le_add_right hedit _)

#print axioms capped_positive_extraction
#print axioms positive_internal_partition

end
end DLP.PaperC

/-! ## Coupling the positive blocks to zero-side rows -/

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle
open scoped Classical BigOperators

noncomputable section

variable {V : Type} [Fintype V]

local instance (priority := 10000) couplingClassicalAdj (G : SimpleGraph V) (u v : V) :
    Decidable (G.Adj u v) := Classical.propDecidable _

private def rowDifferences (G : SimpleGraph V) (W : Finset V)
    (partner : V → Finset V) (u : V) : Finset V :=
  let N := neighborhoodIn G W u
  (N \ partner u) ∪ (partner u \ N)

/-- The unordered pairs changed when each row on U is replaced by the
complete row to its assigned block in W. -/
def bipartiteRowEdits (G : SimpleGraph V) (U W : Finset V) (partner : V → Finset V) :
    Finset (Sym2 V) :=
  (U.sigma (rowDifferences G W partner)).image fun p => s(p.1,p.2)

omit [Fintype V] in
theorem mem_bipartiteRowEdits (G : SimpleGraph V) (U W : Finset V)
    (partner : V → Finset V) (hdis : Disjoint U W)
    {u v : V} (hu : u ∈ U) (hv : v ∈ W) :
    s(u,v) ∈ bipartiteRowEdits G U W partner ↔
      ((G.Adj u v ∧ v ∉ partner u) ∨ (¬G.Adj u v ∧ v ∈ partner u)) := by
  have hr : v ∈ rowDifferences G W partner u ↔
      ((G.Adj u v ∧ v ∉ partner u) ∨ (¬G.Adj u v ∧ v ∈ partner u)) := by
    simp only [rowDifferences, neighborhoodIn, mem_union, mem_sdiff, mem_filter, hv, true_and]
    tauto
  rw [← hr]
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hab, he⟩ := mem_image.mp h
    obtain ⟨ha, hb⟩ := mem_sigma.mp hab
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | h
    · exact hb
    · exact False.elim (Finset.disjoint_left.mp hdis ha (h.1.symm ▸ hv))
  · intro h
    exact mem_image.mpr ⟨⟨u,v⟩, mem_sigma.mpr ⟨hu,h⟩, rfl⟩

omit [Fintype V] in
private theorem row_edits_card (G : SimpleGraph V) (U W : Finset V)
    (partner : V → Finset V) (hdis : Disjoint U W)
    (hW : ∀ u ∈ U, partner u ⊆ W) :
    (bipartiteRowEdits G U W partner).card =
      ∑ u ∈ U, (rowDifferences G W partner u).card := by
  rw [bipartiteRowEdits, ← card_sigma]
  apply card_image_of_injOn
  rintro ⟨u,v⟩ hp ⟨w,z⟩ hq he
  obtain ⟨hu, hv⟩ := mem_sigma.mp hp
  obtain ⟨hw, _⟩ := mem_sigma.mp hq
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | h
  · rfl
  · have hvW : v ∈ W := by
      rcases mem_union.mp hv with h | h
      · exact (mem_filter.mp (mem_sdiff.mp h).1).1
      · exact hW u hu (mem_sdiff.mp h).1
    exact False.elim (Finset.disjoint_left.mp hdis hw (h.2 ▸ hvW))

set_option maxHeartbeats 650000 in
/-- Assign all zero-side rows to positive blocks of maximum overlap and
sum the actual edit costs. The partner classes partition the zero side. -/
theorem coupled_positive_rows (C : Complex V) (c : V → Fin 4) (i : Fin 4)
    (hi : i ≠ 0) (U W : Finset V)
    (hzero : ∀ u ∈ U, c u = 0) (hpos : ∀ v ∈ W, c v = i)
    (blocks : Finset (Finset V)) (hblocks : blocks.Nonempty)
    (hpair : (blocks : Set (Finset V)).PairwiseDisjoint id) (hcover : blocks.biUnion id = W)
    (d L E : ℕ) (hd : 0 < d)
    (hrow : ∀ u ∈ U, d ≤ (neighborhoodIn C.graphᶜ W u).card)
    (hbad : ∀ u ∈ U, (rootedLeeViolations C c u).card ≤ L)
    (hedit : (extractedBlockEdits C.graphᶜ W ∅ blocks).card ≤ E)
    (r ε : ℝ) (hsize : ∀ B ∈ blocks, |(B.card : ℝ) - r| ≤ ε) :
    ∃ partner : V → Finset V, (∀ u ∈ U, partner u ∈ blocks) ∧
      (blocks : Set (Finset V)).PairwiseDisjoint (fun B => U.filter fun u => partner u = B) ∧
      blocks.biUnion (fun B => U.filter fun u => partner u = B) = U ∧
      ((bipartiteRowEdits C.graphᶜ U W partner).card : ℝ) ≤
        (∑ u ∈ U, |((neighborhoodIn C.graphᶜ W u).card : ℝ) - r|) +
          (U.card : ℝ) * (ε + 2 * ((L : ℝ) + E) * blocks.card / d) := by
  let F := C.graphᶜ
  let q : ℝ := blocks.card
  let k := 2 * ((L : ℝ) + E) * q / d
  have hq : 0 < q := by
    change 0 < (blocks.card : ℝ)
    exact_mod_cast card_pos.mpr hblocks
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdis : Disjoint U W := Finset.disjoint_left.mpr fun u hu hw =>
    hi ((hpos u hw).symm.trans (hzero u hu))
  have hx (u : V) : ∃ B : Finset V, u ∈ U → B ∈ blocks ∧
      (neighborhoodIn F W u).card ≤ blocks.card * ((neighborhoodIn F W u) ∩ B).card := by
    obtain ⟨B, hB, hmax⟩ := exists_large_partner_overlap (neighborhoodIn F W u) blocks hblocks
      (hcover.symm ▸ (filter_subset _ _))
    exact ⟨B, fun _ => ⟨hB, hmax⟩⟩
  choose partner hpartner using hx
  have hp (u : V) (hu : u ∈ U) : partner u ⊆ W := fun v hv =>
    hcover ▸ mem_biUnion.mpr ⟨partner u, (hpartner u hu).1, hv⟩
  refine ⟨partner, fun u hu => (hpartner u hu).1, ?_, ?_, ?_⟩
  · intro B hB S hS hne
    apply Finset.disjoint_left.mpr
    intro u huB huS
    exact hne ((mem_filter.mp huB).2.symm.trans (mem_filter.mp huS).2)
  · ext u
    constructor
    · intro hu
      obtain ⟨B, hB, huB⟩ := mem_biUnion.mp hu
      exact (mem_filter.mp huB).1
    · intro hu
      exact mem_biUnion.mpr ⟨partner u, (hpartner u hu).1, mem_filter.mpr ⟨hu,rfl⟩⟩
  have hbnd (u : V) (hu : u ∈ U) :
      ((rowDifferences F W partner u).card : ℝ) ≤
        |((neighborhoodIn F W u).card : ℝ) - r| + (ε + k) := by
    let N := neighborhoodIn F W u
    let B := partner u
    let o : ℝ := (N ∩ B).card
    have hlarge : (d : ℝ) ≤ q * o := by
      have h := (hrow u hu).trans (hpartner u hu).2
      change d ≤ blocks.card * (N ∩ B).card at h
      dsimp [q, o]
      exact_mod_cast h
    have hmin : (d : ℝ) / q ≤ o :=
      (div_le_iff₀ hq).2 (by simpa [mul_comm] using hlarge)
    have ho : 0 < o := (div_pos hd' hq).trans_le hmin
    let cost : ℝ := (rowDifferences F W partner u).card
    let gap := |(N.card : ℝ) - (B.card : ℝ)|
    let X : ℝ := (rootedLeeViolations C c u).card
    let e : ℝ := (extractedBlockEdits F W ∅ blocks).card
    have hw : o * cost ≤ o * gap + 2 * (X + e) :=
      positive_partner_row_edits_le C c i hi u (hzero u hu) W hpos blocks hpair B (hpartner u hu).1
    have huv : cost - gap ≤ 2 * (X + e) / o := by
      apply (le_div_iff₀ ho).2
      rw [sub_mul, mul_comm cost o, mul_comm gap o]
      linarith only [hw]
    have hX : X ≤ (L : ℝ) := by
      dsimp only [X]
      exact_mod_cast hbad u hu
    have he : e ≤ (E : ℝ) := by
      dsimp only [e]
      exact_mod_cast hedit
    have hterm : 2 * (X + e) / o ≤ k := by
      have hn : 2 * (X + e) ≤ 2 * ((L : ℝ) + E) := by linarith only [hX, he]
      calc
        _ ≤ 2 * ((L : ℝ) + E) / o := div_le_div_of_nonneg_right hn ho.le
        _ ≤ 2 * ((L : ℝ) + E) / ((d : ℝ) / q) :=
          div_le_div_of_nonneg_left (by positivity) (div_pos hd' hq) hmin
        _ = k := by rw [div_div_eq_mul_div]
    have hgap : gap ≤ |(N.card : ℝ) - r| + ε := by
      have h := hsize B (hpartner u hu).1
      rw [abs_sub_comm] at h
      exact (abs_sub_le _ r _).trans (add_le_add_right h _)
    change cost ≤ |(N.card : ℝ) - r| + (ε + k)
    linarith only [huv, hterm, hgap]
  change ((bipartiteRowEdits F U W partner).card : ℝ) ≤
    (∑ u ∈ U, |((neighborhoodIn F W u).card : ℝ) - r|) + (U.card : ℝ) * (ε + k)
  rw [row_edits_card F U W partner hdis hp, Nat.cast_sum]
  exact (sum_le_sum hbnd).trans_eq (by simp [sum_add_distrib, nsmul_eq_mul, mul_add])

omit [Fintype V] in
set_option maxHeartbeats 650000 in
/-- Each bipartite edit changes the degree on the positive side at one
vertex. This pays for the size deviation of each zero-side partner class. -/
theorem coupled_partner_size_le (G : SimpleGraph V) (U W : Finset V)
    (hdis : Disjoint U W) (blocks : Finset (Finset V))
    (hpair : (blocks : Set (Finset V)).PairwiseDisjoint id) (hcover : blocks.biUnion id = W)
    (partner : V → Finset V) (hp : ∀ u ∈ U, partner u ∈ blocks)
    (B : Finset V) (hB : B ∈ blocks) (r : ℝ) :
    let A := U.filter fun u => partner u = B
    (B.card : ℝ) * |(A.card : ℝ) - r| ≤
      (∑ v ∈ W, |((neighborhoodIn G U v).card : ℝ) - r|) +
        ((bipartiteRowEdits G U W partner).card : ℝ) := by
  intro A
  let colChanges (v : V) := U.filter fun u => v ∈ rowDifferences G W partner u
  have hBW : B ⊆ W := fun _ hv => hcover ▸ mem_biUnion.mpr ⟨B, hB, hv⟩
  have hpW (u : V) (hu : u ∈ U) : partner u ⊆ W := fun _ hv =>
    hcover ▸ mem_biUnion.mpr ⟨partner u, hp u hu, hv⟩
  have hcol (v : V) (hv : v ∈ B) :
      |(A.card : ℝ) - ((neighborhoodIn G U v).card : ℝ)| ≤ (colChanges v).card := by
    let N := neighborhoodIn G U v
    have hvW := hBW hv
    have htarget (u : V) (hu : u ∈ U) : v ∈ partner u ↔ partner u = B := by
      constructor
      · intro hm
        by_contra hne
        exact Finset.disjoint_left.mp (hpair (hp u hu) hB hne) hm hv
      · intro he
        rwa [he]
    have hs : (A \ N) ∪ (N \ A) = colChanges v := by
      ext u
      by_cases hu : u ∈ U
      · simp only [A, N, neighborhoodIn, colChanges, rowDifferences, mem_union, mem_sdiff,
          mem_filter, hu, hvW, true_and, htarget u hu, G.adj_comm u v]
        tauto
      · simp [A, N, neighborhoodIn, colChanges, hu]
    have ha : ((A \ N).card : ℝ) + (A ∩ N).card = A.card := by
      exact_mod_cast card_sdiff_add_card_inter A N
    have hn : ((N \ A).card : ℝ) + (A ∩ N).card = N.card := by
      rw [inter_comm]
      exact_mod_cast card_sdiff_add_card_inter N A
    have hsep : Disjoint (A \ N) (N \ A) :=
      Finset.disjoint_left.mpr fun _ ha hn => (mem_sdiff.mp ha).2 (mem_sdiff.mp hn).1
    change |(A.card : ℝ) - (N.card : ℝ)| ≤ _
    rw [← hs, card_union_of_disjoint hsep, Nat.cast_add]
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (A \ N).card],
      by linarith [Nat.cast_nonneg (α := ℝ) (N \ A).card]⟩
  have hcount : (∑ v ∈ W, ((colChanges v).card : ℝ)) =
      ((bipartiteRowEdits G U W partner).card : ℝ) := by
    rw [row_edits_card G U W partner hdis hpW, Nat.cast_sum]
    calc
      _ = ∑ v ∈ W, ∑ u ∈ U, if v ∈ rowDifferences G W partner u then (1 : ℝ) else 0 := by
        exact sum_congr rfl fun v _ => natCast_card_filter _ _
      _ = ∑ u ∈ U, ∑ v ∈ W, if v ∈ rowDifferences G W partner u then (1 : ℝ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro u hu
        have hsub : rowDifferences G W partner u ⊆ W := by
          intro v hv
          rcases mem_union.mp hv with h | h
          · exact (mem_filter.mp (mem_sdiff.mp h).1).1
          · exact hpW u hu (mem_sdiff.mp h).1
        have hfilter : W.filter (fun v => v ∈ rowDifferences G W partner u) =
            rowDifferences G W partner u := by
          ext v
          exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hsub h, h⟩⟩
        rw [sum_boole, hfilter]
  calc
    _ = ∑ _v ∈ B, |(A.card : ℝ) - r| := by simp [nsmul_eq_mul]
    _ ≤ ∑ v ∈ B, (|((neighborhoodIn G U v).card : ℝ) - r| + ((colChanges v).card : ℝ)) := by
      apply sum_le_sum
      intro v hv
      let n : ℝ := (neighborhoodIn G U v).card
      calc
        _ ≤ |(A.card : ℝ) - n| + |n - r| := abs_sub_le _ _ _
        _ ≤ ((colChanges v).card : ℝ) + |n - r| := add_le_add_left (hcol v hv) _
        _ = _ := add_comm _ _
    _ ≤ ∑ v ∈ W, (|((neighborhoodIn G U v).card : ℝ) - r| + ((colChanges v).card : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hBW (fun _ _ _ => by positivity)
    _ = _ := by rw [sum_add_distrib, hcount]

set_option maxHeartbeats 650000 in
/-- Finite \(0ii\) coupling: the positive clique partition serves as the
positive side of the completed bipartite systems. -/
theorem zero_positive_coupled_partition (C : Complex V) (c : V → Fin 4) (i : Fin 4)
    (hi : i ≠ 0) (U W : Finset V) (hU : U.Nonempty)
    (hzero : ∀ u ∈ U, c u = 0) (hpos : ∀ v ∈ W, c v = i)
    (d m g L : ℕ) (hm : 0 < m)
    (hcol : ∀ v ∈ W, d ≤ (neighborhoodIn C.graphᶜ U v).card)
    (hrow : ∀ u ∈ U, m + g ≤ (neighborhoodIn C.graphᶜ W u).card)
    (hbad : ∀ u ∈ U, (rootedLeeViolations C c u).card ≤ L)
    (hstart : U.card * L < d * W.card * g) (r : ℝ) :
    ∃ (blocks : Finset (Finset V)) (k : ℕ) (partner : V → Finset V),
      (blocks : Set (Finset V)).PairwiseDisjoint id ∧ blocks.biUnion id = W ∧
      (∀ B ∈ blocks, m ≤ B.card) ∧ blocks.card * m ≤ W.card ∧
      (∀ u ∈ U, partner u ∈ blocks) ∧
      (blocks : Set (Finset V)).PairwiseDisjoint (fun B => U.filter fun u => partner u = B) ∧
      blocks.biUnion (fun B => U.filter fun u => partner u = B) = U ∧
      d * k * g ≤ U.card * (L + blocks.card * L) ∧
      let E := blocks.card * L + W.card * k
      let A := ∑ v ∈ W, |((pivotBlock C.graphᶜ W v).card : ℝ) - r|
      let D := ∑ u ∈ U, |((neighborhoodIn C.graphᶜ W u).card : ℝ) - r|
      let F := D + (U.card : ℝ) * ((A + 2 * E) / m + 2 * ((L : ℝ) + E) * blocks.card / (m + g))
      (extractedBlockEdits C.graphᶜ W ∅ blocks).card ≤ E ∧
      (∀ B ∈ blocks, |(B.card : ℝ) - r| ≤ (A + 2 * E) / m) ∧
      ((bipartiteRowEdits C.graphᶜ U W partner).card : ℝ) ≤ F ∧
      ∀ B ∈ blocks, (B.card : ℝ) * |((U.filter fun u => partner u = B).card : ℝ) - r| ≤
        (∑ v ∈ W, |((neighborhoodIn C.graphᶜ U v).card : ℝ) - r|) + F := by
  obtain ⟨blocks, k, hnon, hpair, hcover, hsize, hcount, hk, hedit⟩ :=
    positive_internal_partition C c i hi U W hU hzero hpos d m g L hm hcol hrow hbad hstart
  let E := blocks.card * L + W.card * k
  let A := ∑ v ∈ W, |((pivotBlock C.graphᶜ W v).card : ℝ) - r|
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsize' (B : Finset V) (hB : B ∈ blocks) :
      |(B.card : ℝ) - r| ≤ (A + 2 * E) / m := by
    apply (le_div_iff₀ hm').2
    have hx := extracted_block_size_mul_error_le C.graphᶜ W ∅ blocks hpair
      (by simp) (by simpa using hcover) B hB r
    have hmB : (m : ℝ) ≤ B.card := by exact_mod_cast hsize B hB
    have hmul := mul_le_mul_of_nonneg_left hmB (abs_nonneg ((B.card : ℝ) - r))
    have he : ((extractedBlockEdits C.graphᶜ W ∅ blocks).card : ℝ) ≤ E := by
      exact_mod_cast hedit
    change (B.card : ℝ) * |(B.card : ℝ) - r| ≤
      A + 2 * ((extractedBlockEdits C.graphᶜ W ∅ blocks).card : ℝ) at hx
    rw [mul_comm (B.card : ℝ)] at hx
    linarith only [hx, hmul, he]
  obtain ⟨partner, hp, hdis, hunion, hbip⟩ := coupled_positive_rows C c i hi U W hzero hpos
    blocks hnon hpair hcover (m + g) L E (lt_of_lt_of_le hm (Nat.le_add_right m g))
    hrow hbad hedit r ((A + 2 * E) / m) hsize'
  dsimp only [A, E] at hbip
  refine ⟨blocks, k, partner, hpair, hcover, hsize, hcount, hp, hdis, hunion, hk,
    hedit, hsize', by simpa only [Nat.cast_add] using hbip, ?_⟩
  intro B hB
  have hUW : Disjoint U W := Finset.disjoint_left.mpr fun v hu hw =>
    hi ((hpos v hw).symm.trans (hzero v hu))
  exact (coupled_partner_size_le C.graphᶜ U W hUW blocks hpair hcover partner hp B hB r).trans
    (add_le_add_right (by simpa only [Nat.cast_add] using hbip) _)

#print axioms mem_bipartiteRowEdits
#print axioms coupled_positive_rows
#print axioms coupled_partner_size_le
#print axioms zero_positive_coupled_partition

end
end DLP.PaperC

