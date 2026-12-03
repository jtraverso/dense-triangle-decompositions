import ThreeBlockPlacementActiveDensity
import ThreeBlockPlacementLowGroup

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

/-- Place the low types of a group and read the remaining degree
records on the physical host. The three post-placement bounds are
the inputs for the current–current labeling, fixed pairs, and stars. -/
theorem placement_low_group_phase (G : Host V I) (FTypes : Set (Multiset I))
    (active current : Finset C) (size : C → ℝ) (types : List (PlacementDemand cell))
    (used : Finset (Sym2 V)) (later : V → C → ℕ) (E F q : ℕ)
    {W m M b₀ A δ ε R τ : ℝ}
    (hUsed : ∀ u v, cell u ∈ active → v ∈ active → placementDirectedDegree cell used u v ≤ E+F)
    (hOrder : types.Pairwise (fun P T => P.count ≤ T.count)) (hLen : types.length ≤ q)
    (hAllowed : ∀ P ∈ types, P.Allows G FTypes)
    (hActive : ∀ P ∈ types, ∀ x, P.Contains x → x ∈ active)
    (hSize : ∀ x ∈ active, m ≤ size x) (hm : 0 < m) (hW : 0 ≤ W) (hA : 0 < A)
    (hb₀ : 0 < b₀) (hR : 0 ≤ R) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hCurrent : ∀ x ∈ current, size x ≤ M)
    (hLater : ∀ x, x ∈ active → x ∉ current → M ≤ ε*size x)
    (hGap : (E : ℝ) ≤ ε*m)
    (hLarge : ∀ P ∈ types, A*(E+1) ≤ (P.count : ℝ) ∧ b₀ ≤ (P.count : ℝ))
    (hWidth : ∀ P ∈ types, ∀ u, P.Contains (cell u) → (P.degree u : ℝ) ≤ (P.count : ℝ)/size (cell u)+W)
    (hLow : ∀ P ∈ types,
      ((∀ x, P.Contains x → x ∈ current) ∧ (P.count : ℝ) ≤ τ*m^2) ∨
      ((∃ x ∈ current, P.Contains x) ∧ ∀ x, P.Contains x → (P.count : ℝ) ≤ R*size x))
    (hDensity : max τ (R/m) ≤ δ)
    (hSmall : 1/m+W/b₀ +
      2*(2*(ε+F/m) + 2*(W/A+W*F/b₀) + (4*(q : ℝ)+2)*(δ+2*(W/m)+W^2/b₀)) < 1)
    (hLedger : ∀ u x, placementDirectedDegree cell (edges G \ used) u x =
      placementLoadSum types u x + later u x) :
    ∃ D : Finset (Finset V),
      IsDecomposition G FTypes (D.biUnion triEdges) D ∧
      Disjoint (D.biUnion triEdges) used ∧
      (∀ e ∈ D.biUnion triEdges, ∀ u ∈ e, cell u ∈ active) ∧
      (∀ u x, placementDirectedDegree cell (edges G \ (used ∪ D.biUnion triEdges)) u x = later u x) ∧
      (∀ u x, cell u ∈ active → x ∈ active →
        (placementDirectedDegree cell (used ∪ D.biUnion triEdges) u x : ℝ) ≤ E+F+q*(R+τ*m+W)) ∧
      (∀ u x, cell u ∈ active → x ∈ active → (cell u ∉ current ∨ x ∉ current) →
        (placementDirectedDegree cell (used ∪ D.biUnion triEdges) u x : ℝ) ≤ E+F+q*(R+W)) ∧
      (∀ u x, cell u ∈ active → x ∈ active → cell u ∉ current → x ∉ current →
        (placementDirectedDegree cell (used ∪ D.biUnion triEdges) u x : ℝ) ≤ E+F+q*(ε*R+W)) := by
  obtain ⟨hThin,hCap,hCross,hOpposite⟩ := placement_low_group_bounds current types size q hm hR hW hτ hε
    hLen (fun P hp x hx => hSize x (hActive P hp x hx)) hCurrent
    (fun P hp x hx => hLater x (hActive P hp x hx)) hWidth hLow
  obtain ⟨D,hD,hApart,hInside,hLoad⟩ :=
    placement_pack_active_density (G := G) FTypes active size types used E F q
      hUsed hOrder hLen hAllowed hActive hSize hm hW hA hb₀ hGap hLarge hWidth
      (fun P hp x y hx hy _ => (hThin P hp x y hx hy).trans hDensity) hSmall
  have hAvail : D.biUnion triEdges ⊆ edges G \ used := by
    intro e he
    obtain ⟨T,hT,hE⟩ := mem_biUnion.mp he
    exact mem_sdiff.mpr ⟨triEdges_subset_edges (hD.1 T hT) hE,disjoint_left.mp hApart he⟩
  have hRecord :=
    (placement_residual_conservation (edges G \ used) (D.biUnion triEdges)
      later hAvail (fun u x => by rw [hLoad]; exact hLedger u x)).1
  have he : (edges G \ used) \ D.biUnion triEdges = edges G \ (used ∪ D.biUnion triEdges) := by
    ext e
    simp only [mem_sdiff,mem_union,not_or,and_assoc]
  have hSpent (u : V) (x : C) (hu : cell u ∈ active) (hx : x ∈ active) :
      (placementDirectedDegree cell (used ∪ D.biUnion triEdges) u x : ℝ) ≤
        E+F+(placementLoadSum types u x : ℝ) := by
    rw [placement_directed_degree_union hApart.symm,hLoad,Nat.cast_add]
    exact add_le_add (by exact_mod_cast hUsed u x hu hx) le_rfl
  exact ⟨D,hD,hApart,hInside,he ▸ hRecord,
    fun u x hu hx => (hSpent u x hu hx).trans (add_le_add le_rfl (hCap u x)),
    fun u x hu hx hn => (hSpent u x hu hx).trans (add_le_add le_rfl (hCross u x hn)),
    fun u x hu hx hnu hnx => (hSpent u x hu hx).trans (add_le_add le_rfl (hOpposite u x hnu hnx))⟩

#print axioms placement_low_group_phase

end

end DLP.PaperC
