import ThreeBlockPlacementNamedInput
import ThreeBlockPlacementPreliminary
import ThreeBlockPlacementCountWindow

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

/-- A triangle of the placed diagram accounts for at most two
neighbors of a fixed vertex. -/
theorem placement_diagram_directed_degree (G : Host V I) (F : Set (Multiset I))
    (D : Finset (Finset V)) (hD : IsDecomposition G F (D.biUnion triEdges) D)
    (u : V) (x : C) : placementDirectedDegree cell (D.biUnion triEdges) u x ≤ 2*D.card := by
  let row (T : Finset V) := if u ∈ T then T.erase u else ∅
  have hCover : (univ.filter (fun v => cell v = x ∧ s(u,v) ∈ D.biUnion triEdges)) ⊆ D.biUnion row := by
    intro v hv
    obtain ⟨T,hT,hEdge⟩ := hD.exists_mem (mem_filter.mp hv).2.2
    obtain ⟨hu,hv,hne⟩ := mem_triEdges.mp hEdge
    exact mem_biUnion.mpr ⟨T,hT,by simpa only [row,ite_eq_left hu,mem_erase] using And.intro hne.symm hv⟩
  have hSize (T : Finset V) (ht : T ∈ D) : (row T).card ≤ 2 := by
    by_cases hu : u ∈ T
    · simp only [row,ite_eq_left hu,card_erase_of_mem hu,(hD.1 T ht).1] <;> decide
    · simp [row,hu]
  calc
    _ ≤ (D.biUnion row).card := card_le_card hCover
    _ ≤ ∑ T ∈ D, (row T).card := card_biUnion_le
    _ ≤ ∑ _T ∈ D, 2 := sum_le_sum hSize
    _ = 2*D.card := by simp [mul_comm]

def placement_initial_count_bound (q named A W b : ℕ) : ℕ :=
  let H := 2*(q*b)
  let D := A+W
  max 2 (max (D+4*D*(H+2*q*D+D)) (2*(H+q*D+named)))

/-- The count gap is chosen after measuring the cost of a tiny
diagram and deciding the width and preliminary cap at its cutoff. -/
theorem placement_choose_initial_count_gap (q named : ℕ) (A W : ℕ → ℕ) :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ StrictMono a ∧
      (∀ i, placement_initial_count_bound q named (A (a i)) (W (a i)) (a i) < a (i+1)) ∧
      ∀ values : Finset ℕ, values.card ≤ q →
        ∃ i ≤ q, ∀ p ∈ values, p < a i ∨ a (i+1) ≤ p :=
  placement_choose_absolute_count_window q (fun b => placement_initial_count_bound q named (A b) (W b) b)

/-- Assemble the frozen diagram, preliminary packing, and named
stars. The available edge set at the end has precisely the record
degrees for the remaining scales and has no edge at a named vertex. -/
theorem placement_initial_residual
    (G : Host V I) (F : Set (Multiset I)) (current : Finset C)
    (size : C → ℝ) (earlier : PlacementDemand cell → ℕ)
    (tiny : Finset (Finset V)) (prelim named : List (PlacementDemand cell))
    (later : V → C → ℕ) (q b b' A W : ℕ)
    (hTiny : IsDecomposition G F (tiny.biUnion triEdges) tiny) (hTinySize : tiny.card ≤ q*b)
    (hGap : placement_initial_count_bound q current.card A W b < b')
    (hOrder : prelim.Pairwise (fun P T => P.count ≤ T.count)) (hLen : prelim.length ≤ q)
    (hPrelim : ∀ P ∈ prelim, P.Allows G F ∧ b' ≤ P.count ∧ P.count ≤ A*(earlier P+1))
    (hSize : ∀ P ∈ prelim, ∀ x, P.Contains x → (earlier P : ℝ)+1 ≤ size x)
    (hWidth : ∀ P ∈ prelim, ∀ u, P.Contains (cell u) →
      (P.degree u : ℝ) ≤ (P.count : ℝ)/size (cell u)+W)
    (hSingleton : ∀ x ∈ current, ∃ u, cell u = x ∧ ∀ w, cell w = x → w = u)
    (hNamed : ∀ P ∈ named, P.Allows G F ∧
      (P.x ∈ current ∨ P.y ∈ current ∨ P.z ∈ current) ∧ b' ≤ P.count)
    (hLedger : ∀ u x, placementDirectedDegree cell (edges G \ tiny.biUnion triEdges) u x =
      placementLoadSum prelim u x + (placementLoadSum named u x + later u x))
    (hLater : ∀ u, cell u ∈ current → ∀ x, later u x = 0) :
    ∃ D : Finset (Finset V),
      IsDecomposition G F (D.biUnion triEdges) D ∧ tiny ⊆ D ∧
      (∀ u x, placementDirectedDegree cell (edges G \ D.biUnion triEdges) u x = later u x) ∧
      (∀ e ∈ edges G \ D.biUnion triEdges, ∀ u ∈ e, cell u ∉ current) ∧
      (∀ u x, cell u ∉ current → x ∉ current →
        placementDirectedDegree cell (D.biUnion triEdges) u x ≤ 2*(q*b)+q*(A+W)+current.card) := by
  let H := 2*(q*b)
  let d := A+W
  let initial := tiny.biUnion triEdges
  have hCap (u : V) (x : C) : placementDirectedDegree cell initial u x ≤ H :=
    (placement_diagram_directed_degree G F tiny hTiny u x).trans (Nat.mul_le_mul_left _ hTinySize)
  have h₂ : 2 ≤ placement_initial_count_bound q current.card A W b := le_max_left _ _
  have hTable : d+4*d*(H+2*q*d+d) ≤ placement_initial_count_bound q current.card A W b :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hHall : 2*(H+q*d+current.card) ≤ placement_initial_count_bound q current.card A W b :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨pieces,hP,hSep,hFree,hPDegree⟩ :=
    placement_pack_preliminary G F size earlier prelim initial H q A W hCap hOrder hLen
      (fun P hp => (hPrelim P hp).1)
      (fun P hp => ⟨(hTable.trans_lt hGap).trans_le (hPrelim P hp).2.1,(hPrelim P hp).2.2⟩)
      hSize hWidth
  obtain ⟨hPlaced,hPlacedLoad⟩ := placement_assemble_phase G F hP hSep
  let afterPrelim := initial ∪ placementEdgeUnion pieces
  have away (ps : List (Finset (Finset V))) (h : ∀ P ∈ ps, Disjoint (P.biUnion triEdges) initial) :
      Disjoint (placementEdgeUnion ps) initial := by
    induction ps with
    | nil => simp [placementEdgeUnion]
    | cons P ps ih =>
        exact disjoint_union_left.mpr
          ⟨h P List.mem_cons_self,ih (fun T ht => h T (List.mem_cons_of_mem _ ht))⟩
  have hSep' := away pieces hFree
  have hSub : placementEdgeUnion pieces ⊆ edges G \ initial := by
    intro e he
    obtain ⟨T,hT,hEdge⟩ := hPlaced.exists_mem he
    exact mem_sdiff.mpr ⟨triEdges_subset_edges (hPlaced.1 T hT) hEdge,disjoint_left.mp hSep' he⟩
  have hLedger₁ (u : V) (x : C) : placementDirectedDegree cell (edges G \ afterPrelim) u x =
      placementLoadSum named u x + later u x := by
    have he : edges G \ afterPrelim = (edges G \ initial) \ placementEdgeUnion pieces := by
      ext e
      simp only [afterPrelim,mem_sdiff,mem_union,not_or,and_assoc]
    rw [he]
    exact (placement_residual_conservation (edges G \ initial) (placementEdgeUnion pieces)
      (fun u x => placementLoadSum named u x + later u x) hSub
      (fun u x => by rw [hPlacedLoad]; exact hLedger u x)).1 u x
  obtain ⟨N,hN,hAvoid,_,hResidual,hNoNamed,hBound⟩ :=
    placement_named_residual G F current afterPrelim named later (H+q*d) hSingleton
      (fun P hp => ⟨(hNamed P hp).1,(hNamed P hp).2.1,
        (h₂.trans hGap.le).trans (hNamed P hp).2.2,(hHall.trans hGap.le).trans (hNamed P hp).2.2⟩)
      (fun u x _ _ => hPDegree u x) hLedger₁ hLater
  let beforeNamed := tiny ∪ pieces.foldr (fun P B => P ∪ B) ∅
  have hBefore : IsDecomposition G F afterPrelim beforeNamed := hTiny.union hPlaced hSep'.symm
  have hAll := hBefore.union hN hAvoid.symm
  let D := beforeNamed ∪ N
  have hD : D.biUnion triEdges = afterPrelim ∪ N.biUnion triEdges := hAll.2.2
  refine ⟨D,hD.symm ▸ hAll,subset_union_left.trans subset_union_left,?_⟩
  rw [hD]
  exact ⟨hResidual,hNoNamed,hBound⟩

#print axioms placement_diagram_directed_degree
#print axioms placement_choose_initial_count_gap
#print axioms placement_initial_residual

end

end DLP.PaperC
