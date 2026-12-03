import ThreeBlockPlacementOrdered
import ThreeBlockPlacementFixedPair

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

/-- The assigned current-pair edges are local records for the two
fixed columns. They have already been separated from the old edges. -/
structure PlacementFixedRows (P : PlacementDemand cell) (used : Finset (Sym2 V))
    (rows : Finset (V × V)) : Prop where
  firstCell : ∀ r ∈ rows, cell r.1 = P.y
  secondCell : ∀ r ∈ rows, cell r.2 = P.z
  avoids : ∀ r ∈ rows, s(r.1,r.2) ∉ used
  count : rows.card = P.count
  left : ∀ u, (rows.filter (fun r => r.1 = u)).card = P.second u
  right : ∀ u, (rows.filter (fun r => r.2 = u)).card = P.third u

private theorem placement_reindex_count {R S A : Type*} [Fintype R] [Fintype S]
    (e : R ≃ S) (f : S → A) (a : A) :
    ((univ : Finset R).filter (fun r => f (e r) = a)).card =
      ((univ : Finset S).filter (fun s => f s = a)).card := by
  refine card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩
  · intro r hr r' hr' he
    exact e.injective he
  · intro s hs
    exact ⟨e.symm s,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hs).2⟩,e.apply_symm_apply s⟩

private theorem placement_fixed_row_count (rows : Finset (V × V)) (f : V × V → V) (u : V) :
    ((univ : Finset (↥rows)).filter (fun r => f r.1 = u)).card =
      (rows.filter (fun r => f r = u)).card := by
  refine card_bij (fun r _ => r.1) ?_ ?_ ?_
  · intro r hr
    exact mem_filter.mpr ⟨r.2,(mem_filter.mp hr).2⟩
  · intro r hr s hs he
    exact Subtype.ext he
  · intro r hr
    obtain ⟨hRow,hEq⟩ := mem_filter.mp hr
    exact ⟨⟨r,hRow⟩,mem_filter.mpr ⟨mem_univ _,hEq⟩,rfl⟩

private theorem placement_pair_of_physical_rows {R : Type*}
    (p : PlacementDemand cell) (rows : Finset R) (a b c : R → V)
    (ha : ∀ r ∈ rows, cell (a r) = p.x) (hb : ∀ r ∈ rows, cell (b r) = p.y)
    (hc : ∀ r ∈ rows, cell (c r) = p.z) :
    placementCellPairs cell ((rows.image (fun r => ({a r,b r,c r} : Finset V))).biUnion triEdges) p.y p.z =
      rows.image (fun r => (b r,c r)) := by
  ext e
  constructor
  · intro he
    obtain ⟨hPair,hu,hv⟩ := mem_filter.mp he
    obtain ⟨_,hUsed⟩ := mem_filter.mp hPair
    obtain ⟨T,hT,hEdge⟩ := mem_biUnion.mp hUsed
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hT
    obtain ⟨h₁,h₂,_⟩ := mem_triEdges.mp hEdge
    simp only [mem_insert,mem_singleton] at h₁ h₂
    have eq₁ : e.1 = b r := by
      rcases h₁ with he | he | he
      · exact False.elim (p.xy ((ha r hr).symm.trans ((congrArg cell he).symm.trans hu)))
      · exact he
      · exact False.elim (p.yz (hu.symm.trans ((congrArg cell he).trans (hc r hr))))
    have eq₂ : e.2 = c r := by
      rcases h₂ with he | he | he
      · exact False.elim (p.xz ((ha r hr).symm.trans ((congrArg cell he).symm.trans hv)))
      · exact False.elim (p.yz ((hb r hr).symm.trans ((congrArg cell he).symm.trans hv)))
      · exact he
    exact mem_image.mpr ⟨r,hr,Prod.ext eq₁.symm eq₂.symm⟩
  · intro he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    have hne : b r ≠ c r := fun he =>
      p.yz ((hb r hr).symm.trans ((congrArg cell he).trans (hc r hr)))
    have hEdge : s(b r,c r) ∈ triEdges ({a r,b r,c r} : Finset V) :=
      mem_triEdges.mpr ⟨by simp,by simp,hne⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      mem_biUnion.mpr ⟨_,mem_image_of_mem _ hr,hEdge⟩⟩,hb r hr,hc r hr⟩

/-- Complete the fixed current-current pair to physical triangles.
The resulting packing uses precisely the supplied fixed pair. -/
theorem placement_realize_fixed_pair (G : Host V I) (F : Set (Multiset I)) (P : PlacementDemand cell)
    (hAllowed : P.Allows G F) (used : Finset (Sym2 V)) (assigned : Finset (V × V))
    (hAssigned : PlacementFixedRows P used assigned) (cap : PlacementCaps P)
    (state : V → C → ℕ) (hState : ∀ u v, placementDirectedDegree cell used u v ≤ state u v)
    (hCap : cap.Bounds state) (hCost : cap.swapCost P.x P.y P.z < P.count) :
    ∃ D, P.Realizes G F D ∧ Disjoint (D.biUnion triEdges) used ∧
      placementCellPairs cell (D.biUnion triEdges) P.y P.z = assigned := by
  let R := ↥assigned
  let rows : Finset R := univ
  let b (r : R) := r.1.1
  let c (r : R) := r.1.2
  let AB := placementCellPairs cell used P.x P.y
  let AC := placementCellPairs cell used P.x P.z
  have hR : Fintype.card R = P.count := (Fintype.card_coe assigned).trans hAssigned.count
  have hRows : rows.card = P.count := by simpa [rows] using hR
  let e : R ≃ Fin P.count := Fintype.equivFinOfCardEq hR
  obtain ⟨a₀,h₀⟩ := placement_column_of_degrees P.first P.count P.firstTotal
  have hFirst (u : V) : (rows.filter (fun r => a₀ (e r) = u)).card = P.first u :=
    (placement_reindex_count e a₀ u).trans (h₀ u)
  have hSecond (u : V) : (rows.filter (fun r => b r = u)).card = P.second u :=
    (placement_fixed_row_count assigned Prod.fst u).trans (hAssigned.left u)
  have hThird (u : V) : (rows.filter (fun r => c r = u)).card = P.third u :=
    (placement_fixed_row_count assigned Prod.snd u).trans (hAssigned.right u)
  obtain ⟨a,ha,hClean⟩ := placement_complete_fixed_pair rows (a₀ ∘ e) b c AB AC
    (cap.degree P.x) (cap.degree P.y) (cap.degree P.z)
    (cap.holes P.x P.y) (cap.holes P.y P.x) (cap.holes P.x P.z) (cap.holes P.z P.x)
    (fun u => (hFirst u).trans_le (cap.first u))
    (fun u => (hSecond u).trans_le (cap.second u))
    (fun u => (hThird u).trans_le (cap.third u))
    (cap.incoming_bound used state hState hCap (Or.inl rfl) (Or.inr (Or.inl rfl)) P.xy)
    (cap.outgoing_bound used state hState hCap (Or.inl rfl) (Or.inr (Or.inl rfl)) P.xy)
    (cap.incoming_bound used state hState hCap (Or.inl rfl) (Or.inr (Or.inr rfl)) P.xz)
    (cap.outgoing_bound used state hState hCap (Or.inl rfl) (Or.inr (Or.inr rfl)) P.xz)
    (by rw [hRows]; exact hCost)
  have haCount (u : V) : (rows.filter (fun r => a r = u)).card = P.first u := (ha u).trans (hFirst u)
  have haCell (r : R) (hr : r ∈ rows) : cell (a r) = P.x := by
    apply P.firstSupport
    rw [← haCount]
    exact card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  have hbCell (r : R) (_hr : r ∈ rows) : cell (b r) = P.y := hAssigned.firstCell _ r.2
  have hcCell (r : R) (_hr : r ∈ rows) : cell (c r) = P.z := hAssigned.secondCell _ r.2
  have hab : PlacementPairClean rows (fun r => (a r,b r)) (placementPhysicalPairs used) := by
    intro r hr
    obtain ⟨hFree,hUnique⟩ := (hClean r hr).1
    exact ⟨fun he => hFree (mem_filter.mpr ⟨he,haCell r hr,hbCell r hr⟩),hUnique⟩
  have hac : PlacementPairClean rows (fun r => (a r,c r)) (placementPhysicalPairs used) := by
    intro r hr
    obtain ⟨hFree,hUnique⟩ := (hClean r hr).2
    exact ⟨fun he => hFree (mem_filter.mpr ⟨he,haCell r hr,hcCell r hr⟩),hUnique⟩
  have hbc : PlacementPairClean rows (fun r => (b r,c r)) (placementPhysicalPairs used) := by
    intro r _
    refine ⟨fun he => hAssigned.avoids r.1 r.2 (mem_filter.mp he).2,?_⟩
    intro s _ hne hEq
    exact hne (Subtype.ext hEq)
  obtain ⟨D,hD,hFree,hCard,hA,hB,hC,hTyped,hImage⟩ :=
    placement_physical_rows_exact G F cell rows a b c P.x P.y P.z P.xy P.xz P.yz
      haCell hbCell hcCell (fun r hr => hAllowed _ _ _ (haCell r hr) (hbCell r hr) (hcCell r hr))
      used hab hac hbc
  refine ⟨D,⟨hD,hCard.trans hRows,fun u hu => (hA u hu).trans (haCount u),
    fun u hu => (hB u hu).trans (hSecond u),fun u hu => (hC u hu).trans (hThird u),hTyped⟩,hFree,?_⟩
  rw [hImage,placement_pair_of_physical_rows P rows a b c haCell hbCell hcCell]
  ext r
  constructor
  · rintro h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    exact s.2
  · intro hr
    exact mem_image.mpr ⟨⟨r,hr⟩,mem_univ _,rfl⟩

#print axioms placement_realize_fixed_pair

end

end DLP.PaperC
