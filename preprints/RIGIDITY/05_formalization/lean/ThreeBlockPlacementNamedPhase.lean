import ThreeBlockPlacementNamedBudget
import ThreeBlockPlacementConservation

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V C I : Type*} [Fintype V] {cell : V → C}

/-- The exact remaining edge ledger supplies all named stars. The two
arm lists come from the degree records at the other endpoints. A
singleton cell has at most one edge to any such endpoint, which
prevents reuse of an arm even across different jobs. -/
theorem placement_pack_named_from_records
    (G : Host V I) (F : Set (Multiset I)) (current : Finset C) (used : Finset (Sym2 V))
    (types : List (PlacementDemand cell)) (later : V → C → ℕ) (initialLoss : ℕ)
    (hSingleton : ∀ x ∈ current, ∃ u, cell u = x ∧ ∀ w, cell w = x → w = u)
    (hTypes : ∀ P ∈ types, P.Allows G F ∧ P.x ∈ current ∧ P.y ∉ current ∧ P.z ∉ current ∧
      2*(initialLoss+current.card) ≤ P.count)
    (hUsed : ∀ u x, cell u ∉ current → x ∉ current →
      placementDirectedDegree cell used u x ≤ initialLoss)
    (hLedger : ∀ u x, placementDirectedDegree cell (edges G \ used) u x =
      placementLoadSum types u x + later u x)
    (hLater : ∀ u, cell u ∈ current → ∀ x, later u x = 0) :
    ∃ D : Finset (Finset V),
      IsDecomposition G F (D.biUnion triEdges) D ∧
      Disjoint (D.biUnion triEdges) used ∧
      (∀ T ∈ D, ∃ u ∈ T, cell u ∈ current) ∧
      (∀ u x, placementDirectedDegree cell (edges G \ (used ∪ D.biUnion triEdges)) u x = later u x) ∧
      (∀ e ∈ edges G \ (used ∪ D.biUnion triEdges), ∀ u ∈ e, cell u ∉ current) ∧
      (∀ u x, cell u ∉ current → x ∉ current →
        placementDirectedDegree cell (used ∪ D.biUnion triEdges) u x ≤ initialLoss+current.card) := by
  let available := edges G \ used
  have hAvailable (u : V) (x : C) :
      placementLoadSum types u x ≤ placementDirectedDegree cell available u x := by
    change _ ≤ placementDirectedDegree cell (edges G \ used) u x
    rw [hLedger]
    exact Nat.le_add_right _ _
  have hCap (u : V) (x : C) (hx : x ∈ current) : placementLoadSum types u x ≤ 1 := by
    obtain ⟨r,_,hr⟩ := hSingleton x hx
    exact (hAvailable u x).trans (placement_singleton_degree_le_one available u r x hr)
  have hJob (P : PlacementDemand cell) (hp : P ∈ types) :
      ∃ L : PlacementStarLists P, ∀ u ∈ L.roots, P.first u = P.count := by
    obtain ⟨u,hu,hRoot⟩ := hSingleton P.x (hTypes P hp).2.1
    have hLoad (v : V) : P.directedLoad v P.x ≤ placementDirectedDegree cell available v P.x :=
      (placement_load_sum_sublist (List.singleton_sublist.mpr hp) v P.x).trans (hAvailable v P.x)
    obtain ⟨hLeft,hRight⟩ := placement_named_arm_records P available u hRoot hLoad
    let L := placement_named_lists P u hu hRoot hLeft hRight
    refine ⟨L,?_⟩
    intro v hv
    rw [show v = u from mem_singleton.mp hv]
    exact placement_singleton_root_degree P u hRoot
  have makeJobs (ts : List (PlacementDemand cell)) (ht : ∀ P ∈ ts, P ∈ types) :
      ∃ jobs : List (PlacementStarJob cell), jobs.map PlacementStarJob.demand = ts ∧
        ∀ J ∈ jobs, ∀ u ∈ J.lists.roots, J.demand.first u = J.demand.count := by
    induction ts with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons P tail ih =>
        obtain ⟨L,hL⟩ := hJob P (ht P List.mem_cons_self)
        obtain ⟨jobs,hJobs,hCount⟩ := ih (fun Q hQ => ht Q (List.mem_cons_of_mem _ hQ))
        let J : PlacementStarJob cell := ⟨P,L⟩
        refine ⟨J::jobs,by rw [List.map_cons,hJobs],?_⟩
        intro K hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hL
        · exact hCount K hk
  obtain ⟨jobs,hJobs,hCount⟩ := makeJobs types (fun _ h => h)
  have hMem (J : PlacementStarJob cell) (hJ : J ∈ jobs) : J.demand ∈ types :=
    hJobs ▸ List.mem_map_of_mem hJ
  have hShape (J : PlacementStarJob cell) (hJ : J ∈ jobs) :
      J.demand.Allows G F ∧
        J.demand.x ∈ current ∧ J.demand.y ∉ current ∧ J.demand.z ∉ current := by
    obtain ⟨ha,hx,hy,hz,_⟩ := hTypes _ (hMem J hJ)
    exact ⟨ha,hx,hy,hz⟩
  have hArm (J : PlacementStarJob cell) (hJ : J ∈ jobs) (e : Sym2 V) (he : e ∈ J.lists.edges) :
      ∃ u v, e = s(u,v) ∧ cell u = J.demand.x ∧ cell v ∉ current ∧
        0 < J.demand.directedLoad v J.demand.x :=
    placement_named_arm_load J current (hShape J hJ).2.1
      (hShape J hJ).2.2.1 (hShape J hJ).2.2.2 he
  have hDisjoint : jobs.Pairwise (fun a b => Disjoint a.lists.edges b.lists.edges) := by
    apply List.pairwise_of_forall_sublist
    intro J K hJK
    have hJ : J ∈ jobs := hJK.subset (by simp)
    have hK : K ∈ jobs := hJK.subset (by simp)
    apply disjoint_left.mpr
    intro e hE₁ hE₂
    obtain ⟨u,v,hE,hu,hv,hLoad⟩ := hArm J hJ e hE₁
    obtain ⟨a,b,hE',ha,hb,hLoad'⟩ := hArm K hK e hE₂
    rcases Sym2.eq_iff.mp (hE.symm.trans hE') with ⟨rfl,rfl⟩ | ⟨hbU,_⟩
    · have he : J.demand.x = K.demand.x := hu.symm.trans ha
      have hh := hJK.map PlacementStarJob.demand
      rw [hJobs] at hh
      have hSum := placement_load_sum_sublist hh v J.demand.x
      change J.demand.directedLoad v J.demand.x + K.demand.directedLoad v J.demand.x ≤ _ at hSum
      have hOne := hCap v J.demand.x (hShape J hJ).2.1
      rw [← he] at hLoad'
      omega
    · exact hb (hbU ▸ (hu.symm ▸ (hShape J hJ).2.1))
  have hFree : ∀ J ∈ jobs, Disjoint J.lists.edges used := by
    intro J hJ
    apply disjoint_left.mpr
    intro e he hU
    obtain ⟨u,v,rfl,hu,_,hLoad⟩ := hArm J hJ e he
    have hLe := placement_load_sum_sublist (List.singleton_sublist.mpr (hMem J hJ)) v J.demand.x
    have hPos : 0 < placementDirectedDegree cell available v J.demand.x :=
      (hLoad.trans_le hLe).trans_le (hAvailable v J.demand.x)
    obtain ⟨w,hw⟩ := card_pos.mp hPos
    obtain ⟨hw,hwE⟩ := (mem_filter.mp hw).2
    obtain ⟨r,_,hRoot⟩ := hSingleton J.demand.x (hShape J hJ).2.1
    have he : w = u := (hRoot w hw).trans (hRoot u hu).symm
    subst w
    exact (mem_sdiff.mp hwE).2 (by rwa [Sym2.eq_swap])
  have hSize : ∀ J ∈ jobs, ∀ u ∈ J.lists.roots, 2*(initialLoss+current.card) ≤ J.demand.first u :=
    fun J hJ u hu => (hCount J hJ u hu).symm ▸ (hTypes _ (hMem J hJ)).2.2.2.2
  have hBudget (u : V) (x : C) (hu : cell u ∉ current) (hx : x ∉ current) :
      placementDirectedDegree cell used u x + placementLoadSum types u x ≤ initialLoss+current.card :=
    Nat.add_le_add (hUsed u x hu hx)
      (placement_named_load_budget current types (fun P hp => (hTypes P hp).2.1) hCap u x hu)
  have plan := placement_named_star_plan current G F (initialLoss+current.card) jobs
    (placementDirectedDegree cell used) hShape hSize (by simpa only [hJobs] using hBudget)
  obtain ⟨pieces,hPlaced,hSep,hAvoid,hFinal⟩ :=
    placement_pack_star_order current G F plan used (fun _ _ => le_rfl) hDisjoint hFree
  have hReal : List.Forall₂ (fun P D => P.Realizes G F D) types pieces := by
    rw [← hJobs,List.forall₂_map_left_iff]
    exact hPlaced.imp (fun _ _ h => h.1)
  obtain ⟨hDecomp,hDegree⟩ := placement_assemble_phase G F hReal hSep
  let D := pieces.foldr (fun T S => T ∪ S) ∅
  have hSpent : D.biUnion triEdges = placementEdgeUnion pieces := hDecomp.2.2
  have hAway : Disjoint (placementEdgeUnion pieces) used := by
    clear hSpent hDecomp hDegree hReal hPlaced hSep hFinal
    induction pieces with
    | nil => simp [placementEdgeUnion]
    | cons T ts ih =>
        exact disjoint_union_left.mpr
          ⟨hAvoid T List.mem_cons_self,ih (fun U hU => hAvoid U (List.mem_cons_of_mem _ hU))⟩
  have hSub : placementEdgeUnion pieces ⊆ available := by
    intro e he
    obtain ⟨T,hT,hET⟩ := hDecomp.exists_mem he
    exact mem_sdiff.mpr ⟨triEdges_subset_edges (hDecomp.1 T hT) hET,disjoint_left.mp hAway he⟩
  have hLedger' (u : V) (x : C) : placementDirectedDegree cell available u x =
      placementDirectedDegree cell (placementEdgeUnion pieces) u x + later u x :=
    (hLedger u x).trans (congrArg (fun d => d + later u x) (hDegree u x).symm)
  obtain ⟨hRemain,hGone⟩ := placement_residual_conservation available (placementEdgeUnion pieces)
    later hSub hLedger'
  have hSet : available \ placementEdgeUnion pieces = edges G \ (used ∪ D.biUnion triEdges) := by
    rw [hSpent]
    ext e
    simp only [available,mem_sdiff,mem_union,not_or,and_assoc]
  have hMeets (T : Finset V) (hT : T ∈ D) : ∃ u ∈ T, cell u ∈ current := by
    have hHelper {js : List (PlacementStarJob cell)} {ps : List (Finset (Finset V))}
        (h : List.Forall₂ (fun J S => J.demand.Realizes G F S ∧
          ∀ T' ∈ S, J.lists.TriangleOn J.lists.roots T') js ps)
        (hRoots : ∀ J ∈ js, J.demand.x ∈ current) :
        ∀ T ∈ ps.foldr (fun S B => S ∪ B) ∅, ∃ u ∈ T, cell u ∈ current := by
      induction h with
      | nil => simp
      | @cons J S js ps hHead hTail ih =>
          intro U hU
          rcases mem_union.mp hU with hFirst | hRest
          · obtain ⟨u,hu,v,_,w,_,rfl⟩ := hHead.2 U hFirst
            exact ⟨u,mem_insert_self _ _,(J.lists.rootCell u hu).symm ▸ hRoots J List.mem_cons_self⟩
          · exact ih (fun K hK => hRoots K (List.mem_cons_of_mem _ hK)) U hRest
    exact hHelper hPlaced (fun J hJ => (hShape J hJ).2.1) T hT
  refine ⟨D,hSpent.symm ▸ hDecomp,hSpent.symm ▸ hAway,hMeets,?_⟩
  refine ⟨hSet ▸ hRemain,?_,?_⟩
  · intro e he u hu hCurrent
    exact hGone u (hLater u hCurrent) e (hSet.symm ▸ he) hu
  · intro u x hu hx
    rw [hSpent]
    exact (hFinal u x).trans (by simpa only [hJobs] using hBudget u x hu hx)

#print axioms placement_pack_named_from_records

end

end DLP.PaperC
