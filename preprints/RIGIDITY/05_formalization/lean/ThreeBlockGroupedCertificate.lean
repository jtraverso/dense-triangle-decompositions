import ThreeBlockPlacementCertificateBridge
import ThreeBlockRecordCertificate
import ThreeBlockRecordDecode

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical DLP.PaperC

noncomputable section

variable {V C I : Type} [Fintype V] [Fintype C] {cell : V → C}

def placementPositiveTypes (p : Finset C → ℕ) : Finset (Finset C) :=
  univ.filter (fun j => 0 < p j)

def placementMarkedVertices (cell : V → C) (named : Finset C) (diagram : Finset (Finset V)) :
    Finset V := (univ.filter (fun v => cell v ∈ named)) ∪ diagram.biUnion id

def placementValidRow (cell : V → C) (adj : C → C → Bool) (p : Finset C → ℕ) (W : ℕ)
    (c : C) (r : Finset C → ℤ) : Prop :=
  (∀ j, 0 ≤ r j) ∧
  (∀ j, c ∉ j ∨ p j = 0 → r j = 0) ∧
  (∀ j, c ∈ j → |(r j : ℝ) - p j / (recordCell cell c).card| ≤ W) ∧
  ∀ x, (∑ j ∈ placementPositiveTypes p, if x ∈ j ∧ c ≠ x then r j else 0) =
    if adj c x then ((recordCell cell x).card : ℤ) else 0

/-- The finite type counts, tiny diagram, and multiplicities of the
bounded-width rows. Only diagram vertices and the named singleton cells
have individual records. -/
structure PlacementGroupedCertificate (G : Host V I) (F : Set (Multiset I))
    (cell : V → C) (adj : C → C → Bool) (named : Finset C)
    (W b b' : ℕ) where
  p : Finset C → ℕ
  diagram : Finset (Finset V)
  fixed : V → Finset C → ℤ
  rows : C → Finset (Finset C → ℤ)
  count : ∀ c, ↥(rows c) → ℕ
  triples : ∀ j ∈ placementPositiveTypes p, j.card = 3
  allowed : ∀ j ∈ placementPositiveTypes p, ∀ T : Finset V,
    T.card = 3 → T.image cell = j → IsAllowed G F T
  gap : ∀ j, p j < b ∨ b' ≤ p j
  diagramDecomposes : IsDecomposition G F (diagram.biUnion triEdges) diagram
  tinyTypes : ∀ T ∈ diagram, 0 < p (T.image cell) ∧ p (T.image cell) < b
  tinyCount : ∀ j, p j < b → (recordTypeFaces cell diagram j).card = p j
  validFixed : ∀ v ∈ placementMarkedVertices cell named diagram, placementValidRow cell adj p W (cell v) (fixed v)
  fixedTiny : ∀ v ∈ placementMarkedVertices cell named diagram,
    ∀ j, p j < b → fixed v j = recordInitialDegree cell diagram v j
  validRows : ∀ c r, r ∈ rows c → placementValidRow cell adj p W c r
  rowsTiny : ∀ c r, r ∈ rows c → ∀ j, p j < b → r j = 0
  widthCard : ∀ c, (rows c).card ≤ (2*W+1) ^ Fintype.card (Finset C)
  cardinality : ∀ c, ∑ r : ↥(rows c), count c r =
    (univ.filter (fun v => cell v = c ∧ v ∉ placementMarkedVertices cell named diagram)).card
  total : ∀ c j, c ∈ j →
    (∑ v ∈ (placementMarkedVertices cell named diagram).filter (fun v => cell v = c), fixed v j) +
      (∑ r : ↥(rows c), (count c r : ℤ)*r.1 j) = (p j : ℤ)

theorem placement_directed_degree_of_template (G : Host V I) (adj : C → C → Bool)
    (hAdj : ∀ u v, G.G.Adj u v ↔ adj (cell u) (cell v) = true) (u : V) (x : C) :
    placementDirectedDegree cell (edges G) u x =
      if adj (cell u) x then (recordCell cell x).card else 0 := by
  unfold placementDirectedDegree
  by_cases h : adj (cell u) x = true
  · simp only [if_pos h]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and, recordCell]
    constructor
    · exact And.left
    · intro hv
      refine ⟨hv,?_⟩
      have := (hAdj u v).mpr (hv.symm ▸ h)
      simpa [edges] using this
  · simp only [if_neg h]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨_,hv,he⟩ := mem_filter.mp hv
    have hEdge : G.G.Adj u v := by simpa [edges] using he
    exact h (hv ▸ (hAdj u v).mp hEdge)

omit [Fintype C] in
theorem placement_zero_diagram_degree {D : Finset (Finset V)} {named : Finset C} {v : V}
    (hv : v ∉ placementMarkedVertices cell named D) (j : Finset C) :
    recordInitialDegree cell D v j = 0 := by
  unfold recordInitialDegree
  have hEmpty : (recordTypeFaces cell D j).filter (fun T => v ∈ T) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro T ht
    exact hv (mem_union_right _ (mem_biUnion.mpr ⟨T,(mem_filter.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩))
  simp [hEmpty]

/-- Decode all multiplicities, including the tiny coordinates fixed
by the diagram, and realize the resulting physical records. -/
theorem placement_grouped_suffices [LinearOrder C] {K q W H b b' L : ℕ}
    (schedule : PlacementRecordsAt (C := C) K q W H b b' L)
    (G : Host V I) (F : Set (Multiset I)) (adj : C → C → Bool) (kept named : Finset C)
    (hAdj : ∀ u v, G.G.Adj u v ↔ adj (cell u) (cell v) = true)
    (hKept : kept.Nonempty) (hK : kept.card ≤ K) (hH : named.card ≤ H)
    (hApart : Disjoint kept named)
    (hSize : ∀ x ∈ kept, L ≤ Fintype.card (ReserveFibre cell x))
    (hOrder : ∀ x y, x ∈ kept → y ∈ kept → x < y →
      Fintype.card (ReserveFibre cell x) ≤ Fintype.card (ReserveFibre cell y))
    (hNamed : ∀ x ∈ named, ∃ u, cell u = x ∧ ∀ v, cell v = x → v = u)
    (hCover : ∀ v, cell v ∈ kept ∪ named)
    (hq : Fintype.card (Finset C) ≤ q)
    (A : PlacementGroupedCertificate G F cell adj named W b b') :
    ∃ D : Finset (Finset V), IsDecomposition G F (edges G) D := by
  let marked := placementMarkedVertices cell named A.diagram
  obtain ⟨d,hKeep,hValid,hTotal,hFree⟩ : ∃ d : V → Finset C → ℤ,
      (∀ v ∈ marked, d v = A.fixed v) ∧
      (∀ v, placementValidRow cell adj A.p W (cell v) (d v)) ∧
      (∀ c j, c ∈ j → (∑ v ∈ univ.filter (fun v => cell v = c), d v j) = (A.p j : ℤ)) ∧
      (∀ v, v ∉ marked → ∀ j, A.p j < b → d v j = 0) := by
    obtain ⟨d,hKeep,hMem,hSum⟩ := record_assign_cell_multiplicities cell marked A.fixed A.rows A.count A.cardinality
    refine ⟨d,hKeep,?_,?_,fun v hv j hj => A.rowsTiny _ _ (hMem v hv) j hj⟩
    · intro v
      by_cases hv : v ∈ marked
      · rw [hKeep v hv]
        exact A.validFixed v hv
      · exact A.validRows _ _ (hMem v hv)
    · intro c j hj
      let fixedCell := marked.filter (fun v => cell v = c)
      let freeCell := univ.filter (fun v => cell v = c ∧ v ∉ marked)
      have hApart : Disjoint fixedCell freeCell := disjoint_left.mpr
        (fun v hv hw => (mem_filter.mp hw).2.2 (mem_filter.mp hv).1)
      have hWhole : (univ.filter (fun v => cell v = c)) = fixedCell ∪ freeCell := by
        ext v
        by_cases hv : v ∈ marked <;> simp [fixedCell,freeCell,hv]
      rw [hWhole,sum_union hApart]
      have hFixed : (∑ v ∈ fixedCell, d v j) = ∑ v ∈ fixedCell, A.fixed v j :=
        sum_congr rfl (fun v hv => congrFun (hKeep v (mem_filter.mp hv).1) j)
      rw [hFixed]
      have hFreeSum : (∑ v ∈ freeCell,d v j) = ∑ r : ↥(A.rows c), (A.count c r : ℤ)*r.1 j := by
        convert hSum c (fun r => r j) using 1
        exact sum_congr (by ext v; simp only [freeCell,mem_filter]) (fun _ _ => rfl)
      rw [hFreeSum]
      convert A.total c j hj using 2
      exact sum_congr (by ext v; simp only [fixedCell,marked,mem_filter]) (fun _ _ => rfl)
  let dn (v : V) (j : Finset C) := (d v j).toNat
  have hCast (v : V) (j : Finset C) : (dn v j : ℤ) = d v j :=
    Int.toNat_of_nonneg ((hValid v).1 j)
  have hFibre (x : C) : (recordCell cell x).card = Fintype.card (ReserveFibre cell x) := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext v; simp only [recordCell,mem_filter])
  have hTinyDegree (v : V) (j : Finset C) (hj : A.p j < b) :
      d v j = recordInitialDegree cell A.diagram v j := by
    by_cases hv : v ∈ marked
    · exact (congrFun (hKeep v hv) j).trans (A.fixedTiny v hv j hj)
    · exact (hFree v hv j hj).trans (placement_zero_diagram_degree hv j).symm
  have hPart (j : Finset C) : A.diagram.filter (fun T => T.image cell = j) =
      recordTypeFaces cell A.diagram j := by
    ext T
    simp only [recordTypeFaces,mem_filter]
    refine and_congr_right (fun _ => ?_)
    constructor <;> intro h <;> ext c <;>
      simpa only [mem_image] using Iff.of_eq (congrArg (fun s : Finset C => c ∈ s) h)
  apply placement_suffices_unordered_records K q W H b b' L schedule G F kept named
    (placementPositiveTypes A.p) A.p dn A.diagram hKept hK hH hApart hSize hOrder hNamed
    ((card_le_univ _).trans hq) A.triples
  · intro j hj T hT he
    apply A.allowed j hj T hT
    ext x
    simpa only [mem_image] using Iff.of_eq (congrArg (fun s : Finset C => x ∈ s) he)
  · intro j hj c hc
    have hp : 0 < A.p j := (mem_filter.mp hj).2
    let fibre := (univ : Finset V).filter (fun v => cell v = c)
    have ht : (∑ v ∈ fibre, d v j) = (A.p j : ℤ) := hTotal c j hc
    have hn : fibre.Nonempty := nonempty_of_ne_empty (fun h => by
      rw [h,sum_empty] at ht
      exact hp.ne' (by exact_mod_cast ht.symm))
    obtain ⟨v,hv⟩ := hn
    have he : cell v = c := (mem_filter.mp hv).2
    exact he ▸ hCover v
  · exact fun j _ => A.gap j
  · intro j _ v hv
    have h := (hValid v).2.2.1 j hv
    rw [hFibre] at h
    exact_mod_cast (by
      rw [← hCast v j] at h
      exact h)
  · intro j _ v hv
    simp [dn,(hValid v).2.1 j (Or.inl hv)]
  · intro j _ c hc
    have he := hTotal c j hc
    apply Int.ofNat_inj.mp
    push_cast
    simpa only [hCast] using he
  · intro v c
    have he := (hValid v).2.2.2 c
    rw [placement_directed_degree_of_template G adj hAdj]
    apply Int.ofNat_inj.mp
    push_cast
    convert he.symm using 1
    apply sum_congr rfl
    intro j _
    by_cases h : c ∈ j ∧ cell v ≠ c <;> simp [h,hCast]
  · exact A.diagramDecomposes
  · intro j _ hb
    rw [hPart]
    exact A.tinyCount j hb
  · intro j _ hb v
    rw [hPart]
    apply Int.ofNat_inj.mp
    rw [hCast,hTinyDegree v j hb]
    rfl

#print axioms placement_grouped_suffices

end

end DLP.PaperC
