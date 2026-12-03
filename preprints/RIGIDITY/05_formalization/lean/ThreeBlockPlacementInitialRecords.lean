import ThreeBlockPlacementInitialPhase

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

theorem placement_load_sum_split (types : List (PlacementDemand cell))
    (test : PlacementDemand cell → Bool) (u : V) (x : C) :
    placementLoadSum (types.filter test) u x +
      placementLoadSum (types.filter (fun P => !test P)) u x = placementLoadSum types u x := by
  induction types with
  | nil => simp [placementLoadSum]
  | cons P tail ih =>
      cases h : test P <;>
        simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,ite_eq_left,ite_eq_right,
          Bool.false_eq_true,not_false_eq_true,placementLoadSum,List.map_cons,List.sum_cons] at ih ⊢ <;>
        omega

private theorem placement_demand_load_of_absent_cell (P : PlacementDemand cell) (u : V)
    (h : ¬ P.Contains (cell u)) (x : C) : P.directedLoad u x = 0 := by
  have h₁ : P.first u = 0 := Nat.eq_zero_of_not_pos
    (fun hp => h (Or.inl (P.firstSupport u hp).symm))
  have h₂ : P.second u = 0 := Nat.eq_zero_of_not_pos
    (fun hp => h (Or.inr (Or.inl (P.secondSupport u hp).symm)))
  have h₃ : P.third u = 0 := Nat.eq_zero_of_not_pos
    (fun hp => h (Or.inr (Or.inr (P.thirdSupport u hp).symm)))
  simp [PlacementDemand.directedLoad,PlacementDemand.degree,h₁,h₂,h₃]

def PlacementDemand.touchesNamed (P : PlacementDemand cell) (current : Finset C) : Prop :=
  P.x ∈ current ∨ P.y ∈ current ∨ P.z ∈ current

/-- Split the original ledger at the absolute count gap and the
preliminary count bound. The tiny pieces are the certified diagram.
Their exact records, together with those of the placed preliminary
and named types, leave precisely the original records of the other
types on the physical residual. -/
theorem placement_initial_from_records (G : Host V I) (F : Set (Multiset I)) (current : Finset C)
    (size : C → ℝ) (earlier : PlacementDemand cell → ℕ) (types : List (PlacementDemand cell))
    (tinyPieces : List (Finset (Finset V))) (q b b' A W : ℕ)
    (hGap : placement_initial_count_bound q current.card A W b < b')
    (hOrder : types.Pairwise (fun P Q => P.count ≤ Q.count)) (hLen : types.length ≤ q)
    (hAllowed : ∀ P ∈ types, P.Allows G F)
    (hCounts : ∀ P ∈ types, P.count < b ∨ b' ≤ P.count)
    (hTiny : List.Forall₂ (fun P D => P.Realizes G F D)
      (types.filter (fun P => decide (P.count < b))) tinyPieces)
    (hSep : tinyPieces.Pairwise (fun D E => Disjoint (D.biUnion triEdges) (E.biUnion triEdges)))
    (hSize : ∀ P ∈ types, b ≤ P.count → ¬ P.touchesNamed current →
      ∀ x, P.Contains x → (earlier P : ℝ)+1 ≤ size x)
    (hWidth : ∀ P ∈ types, b ≤ P.count → ¬ P.touchesNamed current →
      ∀ u, P.Contains (cell u) → (P.degree u : ℝ) ≤ (P.count : ℝ)/size (cell u)+W)
    (hSingleton : ∀ x ∈ current, ∃ u, cell u = x ∧ ∀ w, cell w = x → w = u)
    (hLedger : ∀ u x, placementDirectedDegree cell (edges G) u x = placementLoadSum types u x) :
    ∃ (D : Finset (Finset V)) (remaining : List (PlacementDemand cell)),
      IsDecomposition G F (D.biUnion triEdges) D ∧
      (tinyPieces.foldr (fun T S => T ∪ S) ∅) ⊆ D ∧
      remaining.Sublist types ∧
      (∀ P, P ∈ remaining ↔ P ∈ types ∧ b ≤ P.count ∧ ¬ P.touchesNamed current ∧
        A*(earlier P+1) ≤ P.count) ∧
      (∀ u x, placementDirectedDegree cell (edges G \ D.biUnion triEdges) u x =
        placementLoadSum remaining u x) ∧
      (∀ e ∈ edges G \ D.biUnion triEdges, ∀ u ∈ e, cell u ∉ current) ∧
      (∀ u x, cell u ∉ current → x ∉ current →
        placementDirectedDegree cell (D.biUnion triEdges) u x ≤ 2*(q*b)+q*(A+W)+current.card) := by
  let isTiny (P : PlacementDemand cell) := decide (P.count < b)
  let hasName (P : PlacementDemand cell) := decide (P.touchesNamed current)
  let isPrelim (P : PlacementDemand cell) := decide (P.count < A*(earlier P+1))
  let small := types.filter isTiny
  let kept := types.filter (fun P => !isTiny P)
  let named := kept.filter hasName
  let unnamed := kept.filter (fun P => !hasName P)
  let prelim := unnamed.filter isPrelim
  let remaining := unnamed.filter (fun P => !isPrelim P)
  have hKept (P : PlacementDemand cell) : P ∈ kept ↔ P ∈ types ∧ b ≤ P.count := by
    simp [kept,isTiny]
  have hNamed (P : PlacementDemand cell) : P ∈ named ↔
      P ∈ types ∧ b ≤ P.count ∧ P.touchesNamed current := by
    simp [named,hasName,hKept,and_assoc]
  have hUnnamed (P : PlacementDemand cell) : P ∈ unnamed ↔
      P ∈ types ∧ b ≤ P.count ∧ ¬ P.touchesNamed current := by
    simp [unnamed,hasName,hKept,and_assoc]
  have hPrelim (P : PlacementDemand cell) : P ∈ prelim ↔
      P ∈ types ∧ b ≤ P.count ∧ ¬ P.touchesNamed current ∧ P.count < A*(earlier P+1) := by
    simp [prelim,isPrelim,hUnnamed,and_assoc]
  have hRemaining (P : PlacementDemand cell) : P ∈ remaining ↔
      P ∈ types ∧ b ≤ P.count ∧ ¬ P.touchesNamed current ∧ A*(earlier P+1) ≤ P.count := by
    simp [remaining,isPrelim,hUnnamed,and_assoc]
  have hB' (P : PlacementDemand cell) (hp : P ∈ types) (hb : b ≤ P.count) : b' ≤ P.count :=
    (hCounts P hp).resolve_left (Nat.not_lt.mpr hb)
  let D₀ := tinyPieces.foldr (fun T S => T ∪ S) ∅
  obtain ⟨hDiagram,hDiagramLoad⟩ := placement_assemble_phase G F hTiny hSep
  have hD₀ : D₀.biUnion triEdges = placementEdgeUnion tinyPieces := hDiagram.2.2
  have hSub : D₀.biUnion triEdges ⊆ edges G := by
    intro e he
    obtain ⟨T,hT,hEdge⟩ := mem_biUnion.mp he
    exact triEdges_subset_edges (hDiagram.1 T hT) hEdge
  have hDiagramSize {ts : List (PlacementDemand cell)} {ps : List (Finset (Finset V))}
      (h : List.Forall₂ (fun P D => P.Realizes G F D) ts ps) :
      (ps.foldr (fun T S => T ∪ S) ∅).card ≤ (ts.map PlacementDemand.count).sum := by
    induction h with
    | nil => exact le_rfl
    | @cons P D ts ps hD _ ih =>
        exact (card_union_le _ _).trans (Nat.add_le_add hD.count.le ih)
  have hSmall : (small.map PlacementDemand.count).sum ≤ small.length*b := by
    have h := List.sum_le_length_nsmul (l := small.map PlacementDemand.count) b (by
      intro p hp
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hp
      exact (of_decide_eq_true (List.mem_filter.mp hP).2).le)
    simpa only [List.length_map,nsmul_eq_mul,Nat.cast_id] using h
  have hSmallLen : small.length ≤ q := (List.Sublist.length_le List.filter_sublist).trans hLen
  have hSize₀ : D₀.card ≤ q*b :=
    (hDiagramSize hTiny).trans (hSmall.trans (Nat.mul_le_mul_right _ hSmallLen))
  have hLedger₀ (u : V) (x : C) : placementDirectedDegree cell (edges G \ D₀.biUnion triEdges) u x =
      placementLoadSum prelim u x + (placementLoadSum named u x + placementLoadSum remaining u x) := by
    have h₂ := placement_load_sum_split kept hasName u x
    have h₃ := placement_load_sum_split unnamed isPrelim u x
    change placementLoadSum named u x + placementLoadSum unnamed u x = placementLoadSum kept u x at h₂
    change placementLoadSum prelim u x + placementLoadSum remaining u x = placementLoadSum unnamed u x at h₃
    have h := placement_residual_conservation (edges G) (D₀.biUnion triEdges)
      (fun u x => placementLoadSum kept u x) hSub (fun v y => by
        rw [hD₀,hDiagramLoad,hLedger]
        exact (placement_load_sum_split types isTiny v y).symm)
    rw [h.1,h₂.symm,h₃.symm]
    omega
  have hNoNamed (u : V) (hu : cell u ∈ current) (x : C) : placementLoadSum remaining u x = 0 := by
    unfold placementLoadSum
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro n hn
    obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hn
    have h : ¬ P.Contains (cell u) := by
      intro he
      apply ((hRemaining P).mp hp).2.2.1
      rcases he with he | he | he
      · exact Or.inl (he.symm ▸ hu)
      · exact Or.inr (Or.inl (he.symm ▸ hu))
      · exact Or.inr (Or.inr (he.symm ▸ hu))
    exact placement_demand_load_of_absent_cell P u h x
  have hPreSub : prelim.Sublist types :=
    List.filter_sublist.trans (List.filter_sublist.trans List.filter_sublist)
  have hRemainSub : remaining.Sublist types :=
    List.filter_sublist.trans (List.filter_sublist.trans List.filter_sublist)
  obtain ⟨D,hD,hKeep,hDegrees,hFree,hBound⟩ :=
    placement_initial_residual G F current size earlier D₀ prelim named
      (placementLoadSum remaining) q b b' A W (hD₀.symm ▸ hDiagram) hSize₀ hGap
      (hOrder.sublist hPreSub) (hPreSub.length_le.trans hLen)
      (fun P hp => by
        obtain ⟨hP,hb,_,hCount⟩ := (hPrelim P).mp hp
        exact ⟨hAllowed P hP,hB' P hP hb,hCount.le⟩)
      (fun P hp => by
        obtain ⟨hP,hb,hn,_⟩ := (hPrelim P).mp hp
        exact hSize P hP hb hn)
      (fun P hp => by
        obtain ⟨hP,hb,hn,_⟩ := (hPrelim P).mp hp
        exact hWidth P hP hb hn)
      hSingleton
      (fun P hp => by obtain ⟨hP,hb,hn⟩ := (hNamed P).mp hp; exact ⟨hAllowed P hP,hn,hB' P hP hb⟩)
      hLedger₀ hNoNamed
  exact ⟨D,remaining,hD,hKeep,hRemainSub,hRemaining,hDegrees,hFree,hBound⟩

#print axioms placement_initial_from_records

end

end DLP.PaperC
