import ThreeBlockPlacementFixedOrdered
import ThreeBlockPlacementScaleBudget
import ThreeBlockPlacementConservation

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

theorem placement_within_directed_degree (active : Finset C) (used : Finset (Sym2 V))
    (u : V) (y : C) :
    placementDirectedDegree cell (placementWithin cell active used) u y =
      if cell u ∈ active ∧ y ∈ active then placementDirectedDegree cell used u y else 0 := by
  unfold placementDirectedDegree
  by_cases h : cell u ∈ active ∧ y ∈ active
  · rw [ite_eq_left h]
    congr 1
    ext v
    simp only [mem_filter,mem_univ,true_and,placementWithin]
    refine ⟨fun hv => ⟨hv.1,hv.2.1⟩,?_⟩
    rintro ⟨hv,he⟩
    refine ⟨hv,he,fun w hw => ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact h.1
    · exact hv.symm ▸ h.2
  · rw [ite_eq_right h]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨_,he⟩ := mem_filter.mp hv
    obtain ⟨hvY,hE⟩ := he
    obtain ⟨_,hA⟩ := mem_filter.mp hE
    exact h ⟨hA u (Sym2.mem_mk_left _ _),hvY ▸ hA v (Sym2.mem_mk_right _ _)⟩

private theorem placement_pieces_inside {G : Host V I} {F : Set (Multiset I)}
    (active : Finset C) {types : List (PlacementDemand cell)} {pieces : List (Finset (Finset V))}
    (hReal : List.Forall₂ (fun P D => P.Realizes G F D) types pieces)
    (hActive : ∀ P ∈ types, ∀ x, P.Contains x → x ∈ active) :
    ∀ e ∈ placementEdgeUnion pieces, ∀ u ∈ e, cell u ∈ active := by
  induction hReal with
  | nil => simp [placementEdgeUnion]
  | @cons P D types pieces hD hTail ih =>
      intro e he u hu
      change e ∈ D.biUnion triEdges ∪ placementEdgeUnion pieces at he
      rcases mem_union.mp he with he | he
      · obtain ⟨T,hT,hTE⟩ := mem_biUnion.mp he
        have hUE : u ∈ T := by
          refine Sym2.inductionOn (f := fun e => e ∈ triEdges T → u ∈ e → u ∈ T) e ?_ hTE hu
          intro a b hab hU
          obtain ⟨ha,hb,_⟩ := mem_triEdges.mp hab
          rcases Sym2.mem_iff.mp hU with rfl | rfl
          · exact ha
          · exact hb
        exact hActive P List.mem_cons_self _ ((P.hasType_meets (hD.typed T hT) _).mp ⟨u,hUE,rfl⟩)
      · exact ih (fun Q hQ => hActive Q (List.mem_cons_of_mem _ hQ)) e he u hu

/-- The density-budget phase only sees used edges between active cells.
This permits an earlier group to be already fully covered. The output
still avoids every used edge of the original host. -/
theorem placement_pack_active_density {G : Host V I} (FTypes : Set (Multiset I))
    (active : Finset C) (size : C → ℝ) (types : List (PlacementDemand cell))
    (used : Finset (Sym2 V)) (E F q : ℕ) {W m₀ b₀ A δ ε : ℝ}
    (hUsed : ∀ u v, cell u ∈ active → v ∈ active → placementDirectedDegree cell used u v ≤ E+F)
    (hOrder : types.Pairwise (fun P T => P.count ≤ T.count)) (hLen : types.length ≤ q)
    (hAllow : ∀ P ∈ types, P.Allows G FTypes)
    (hActive : ∀ P ∈ types, ∀ x, P.Contains x → x ∈ active)
    (hSize : ∀ x ∈ active, m₀ ≤ size x) (hm₀ : 0 < m₀) (hW : 0 ≤ W) (hA : 0 < A) (hb₀ : 0 < b₀)
    (hGap : (E : ℝ) ≤ ε*m₀)
    (hLarge : ∀ P ∈ types, A*(E+1) ≤ (P.count : ℝ) ∧ b₀ ≤ (P.count : ℝ))
    (hWidth : ∀ P ∈ types, ∀ u, P.Contains (cell u) → (P.degree u : ℝ) ≤ (P.count : ℝ)/size (cell u)+W)
    (hThin : ∀ P ∈ types, ∀ x y, P.Contains x → P.Contains y → x ≠ y → (P.count : ℝ)/(size x*size y) ≤ δ)
    (hSmall : 1/m₀+W/b₀ +
      2*(2*(ε+F/m₀) + 2*(W/A+W*F/b₀) + (4*(q : ℝ)+2)*(δ+2*(W/m₀)+W^2/b₀)) < 1) :
    ∃ D : Finset (Finset V),
      IsDecomposition G FTypes (D.biUnion triEdges) D ∧
      Disjoint (D.biUnion triEdges) used ∧
      (∀ e ∈ D.biUnion triEdges, ∀ u ∈ e, cell u ∈ active) ∧
      (∀ u v, placementDirectedDegree cell (D.biUnion triEdges) u v = placementLoadSum types u v) := by
  let used' := placementWithin cell active used
  let size' x := max m₀ (size x)
  have hUsed' (u : V) (v : C) : placementDirectedDegree cell used' u v ≤ E+F := by
    rw [placement_within_directed_degree]
    split
    · rename_i h
      exact hUsed u v h.1 h.2
    · exact Nat.zero_le _
  have hSize' (P : PlacementDemand cell) (hP : P ∈ types) (x : C) (hx : P.Contains x) :
      size' x = size x := max_eq_right (hSize x (hActive P hP x hx))
  obtain ⟨pieces,hPieces,hSep,hAvoid,_⟩ :=
    placement_pack_by_density_budget G FTypes size' types used' E F q hUsed' hOrder hLen hAllow
      (fun _ => le_max_left _ _) hm₀ hW hA hb₀ hGap hLarge
      (fun P hp u hu => by rw [hSize' P hp _ hu]; exact hWidth P hp u hu)
      (fun P hp x y hx hy hne => by rw [hSize' P hp _ hx,hSize' P hp _ hy]; exact hThin P hp x y hx hy hne)
      hSmall
  obtain ⟨hD,hLoad⟩ := placement_assemble_phase G FTypes hPieces hSep
  let D := pieces.foldr (fun P S => P ∪ S) ∅
  have he : D.biUnion triEdges = placementEdgeUnion pieces := hD.2.2
  have hInside := placement_pieces_inside active hPieces hActive
  have sep (ps : List (Finset (Finset V))) (h : ∀ P ∈ ps, Disjoint (P.biUnion triEdges) used') :
      Disjoint (placementEdgeUnion ps) used' := by
    induction ps with
    | nil => simp [placementEdgeUnion]
    | cons P ps ih =>
        exact disjoint_union_left.mpr
          ⟨h P List.mem_cons_self,ih (fun T ht => h T (List.mem_cons_of_mem _ ht))⟩
  have hFree : Disjoint (placementEdgeUnion pieces) used := by
    apply disjoint_left.mpr
    intro e he' hE
    exact disjoint_left.mp (sep pieces hAvoid) he' (mem_filter.mpr ⟨hE,hInside e he'⟩)
  exact ⟨D,he.symm ▸ hD,he.symm ▸ hFree,he.symm ▸ hInside,he.symm ▸ hLoad⟩

#print axioms placement_within_directed_degree
#print axioms placement_pack_active_density

end

end DLP.PaperC
