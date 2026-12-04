module

public import SlackTransferBudget
public import R16ReserveDeletion
public import DLP.TypedEncoding

@[expose] public section

open DLP Finset SimpleGraph TypedTriangle
open scoped Classical

noncomputable section

namespace DLP.PaperC.SlackTransfer

variable {V : Type} [Fintype V]

def commonEdges (C H : Complex V) : Finset (Sym2 V) :=
  C.graph.edgeFinset ∩ H.graph.edgeFinset

def exceptionalEdges (C H : Complex V) : Finset (Sym2 V) :=
  H.graph.edgeFinset \ C.graph.edgeFinset

def deletedReferenceEdges (C H : Complex V) (U : Finset (Sym2 V)) : Finset (Sym2 V) :=
  (C.graph.edgeFinset \ H.graph.edgeFinset) ∪ U

theorem encoded_edges (C : Complex V) :
    edges (TypedEncoding.host C) = C.graph.edgeFinset := by
  ext e
  constructor
  · intro he
    exact mem_edgeFinset.mpr (Finset.mem_filter.mp he).2
  · intro he
    exact Finset.mem_filter.mpr ⟨mem_univ _, mem_edgeFinset.mp he⟩

theorem common_union_exceptional (C H : Complex V) :
    commonEdges C H ∪ exceptionalEdges C H = H.graph.edgeFinset := by
  ext e
  simp only [commonEdges, exceptionalEdges, mem_union, mem_inter, mem_sdiff]
  tauto

theorem common_disjoint_exceptional (C H : Complex V) :
    Disjoint (commonEdges C H) (exceptionalEdges C H) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact (mem_sdiff.mp hf).2 ((mem_inter.mp he).1)

/-- The reference faces that survived both kinds of edits. -/
def retainedReference (C H : Complex V) (U : Finset (Sym2 V)) : Complex V :=
  DLP.Published.Lee.restrictGraph
    ⟨C.graph, C.faces ∩ H.faces, fun T hT => C.face_valid T (mem_inter.mp hT).1⟩
    (C.graph.deleteEdges (deletedReferenceEdges C H U : Set (Sym2 V)))

/-- All target faces on the same residual skeleton. -/
def residualTarget (C H : Complex V) (U : Finset (Sym2 V)) : Complex V :=
  DLP.Published.Lee.restrictGraph H (retainedReference C H U).graph

theorem mem_retainedReference (C H : Complex V) (U : Finset (Sym2 V)) (T : Finset V) :
    T ∈ (retainedReference C H U).faces ↔
      T ∈ C.faces ∧ T ∈ H.faces ∧ (retainedReference C H U).graph.IsNClique 3 T := by
  simp only [retainedReference, DLP.Round16.mem_restrictGraph_faces, mem_inter]
  tauto

theorem retained_edges (C H : Complex V) (U : Finset (Sym2 V)) :
    (retainedReference C H U).graph.edgeFinset = commonEdges C H \ U := by
  ext e
  have he : e ∈ (retainedReference C H U).graph.edgeFinset ↔
      e ∈ (C.graph.deleteEdges (deletedReferenceEdges C H U : Set (Sym2 V))).edgeSet :=
    mem_edgeFinset
  rw [he, edgeSet_deleteEdges]
  simp only [Set.mem_sdiff, Finset.mem_coe, deletedReferenceEdges, commonEdges, mem_sdiff,
    mem_union, mem_inter, mem_edgeFinset]
  tauto

theorem retained_graph_le (C H : Complex V) (U : Finset (Sym2 V)) :
    (retainedReference C H U).graph ≤ C.graph :=
  fun _ _ h => (deleteEdges_adj.mp h).1

theorem retained_faces_subset_ref (C H : Complex V) (U : Finset (Sym2 V)) :
    (retainedReference C H U).faces ⊆ C.faces :=
  fun T hT => ((mem_retainedReference C H U T).mp hT).1

theorem retained_faces_subset_residual (C H : Complex V) (U : Finset (Sym2 V)) :
    (retainedReference C H U).faces ⊆ (residualTarget C H U).faces := by
  intro T hT
  exact mem_filter.mpr ((mem_retainedReference C H U T).mp hT).2

/-- Lost permitted completions whose three edges were in the common skeleton
before the repair. Graph deletions outside that skeleton do not spend this budget. -/
def commonFaceLoss (C H : Complex V) (u v : V) : Finset V :=
  (C.link u v \ H.link u v).filter fun w =>
    s(u, w) ∈ commonEdges C H ∧ s(v, w) ∈ commonEdges C H

/-- Common-skeleton face losses and incident edge losses enter different
coordinates of the DLP density budget. -/
theorem residual_density [Nonempty V] (C H : Complex V) (U : Finset (Sym2 V))
    {d₁ d₂ δG δF : ℝ} (hd : C.Dense d₁ d₂)
    (hE : ∀ x, ((incident (deletedReferenceEdges C H U) x).card : ℝ) ≤ δG * C.order)
    (hF : ∀ u v, s(u, v) ∈ commonEdges C H →
      ((commonFaceLoss C H u v).card : ℝ) ≤ δF * C.order) :
    (retainedReference C H U).Dense (d₁ + δG) (d₂ + δF) ∧
      (residualTarget C H U).Dense (d₁ + δG) (d₂ + δF) := by
  let R := retainedReference C H U
  have hg : R.graph ≤ C.graph := retained_graph_le C H U
  obtain ⟨_, _, _, hN, _⟩ := DLP.Round16.reserve_deletion_geometry C
    (deletedReferenceEdges C H U) hE
  have hN' (x : V) : (((C.nbrs x) \ (R.nbrs x)).card : ℝ) ≤ δG * C.order := hN x
  have hedge (a b : V) (hab : R.graph.Adj a b) : s(a, b) ∈ commonEdges C H := by
    have he : s(a, b) ∈ R.graph.edgeFinset := mem_edgeFinset.mpr hab
    rw [retained_edges] at he
    exact (mem_sdiff.mp he).1
  have hface (u v : V) (huv : R.graph.Adj u v) :
      ((((C.link u v) ∩ R.common u v) \ R.link u v).card : ℝ) ≤ δF * C.order := by
    have hsub : ((C.link u v ∩ R.common u v) \ R.link u v) ⊆ commonFaceLoss C H u v := by
      intro w hw
      obtain ⟨hmem, hnot⟩ := mem_sdiff.mp hw
      obtain ⟨hC, hR⟩ := mem_inter.mp hmem
      obtain ⟨huw, hvw⟩ := R.mem_common.mp hR
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hC, ?_⟩, hedge u w huw, hedge v w hvw⟩
      intro hH
      exact hnot (R.mem_link.mpr ((mem_retainedReference C H U {u, v, w}).mpr
        ⟨C.mem_link.mp hC, H.mem_link.mp hH, is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩⟩))
    have hcount : ((((C.link u v) ∩ R.common u v) \ R.link u v).card : ℝ) ≤
        (commonFaceLoss C H u v).card := by exact_mod_cast card_le_card hsub
    exact hcount.trans (hF u v (hedge u v huv))
  have hn := C.order_pos (Classical.choice ‹Nonempty V›)
  have hR := (DLP.R10.sparse_deletion_geometry C R (Classical.choice ‹Nonempty V›)
    hd hg hN' hface).1
  rw [mul_div_cancel_right₀ δG hn.ne', mul_div_cancel_right₀ δF hn.ne'] at hR
  refine ⟨hR, hR.degree, ?_⟩
  intro u v huv
  have hmissing : (residualTarget C H U).missing u v ⊆ R.missing u v := by
    intro w hw
    obtain ⟨hwc, hwl⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨hwc, fun hr => hwl ((residualTarget C H U).mem_link.mpr
      (retained_faces_subset_residual C H U (R.mem_link.mp hr)))⟩
  have hcount : (((residualTarget C H U).missing u v).card : ℝ) ≤
      (R.missing u v).card := by exact_mod_cast card_le_card hmissing
  exact hcount.trans (hR.missing u v huv)

/-- The discarded incident reference edges are bounded by the original
deletion allowance plus the common sides used by the repair. -/
theorem reference_deletion_incident_le (C H : Complex V) (u v z : Sym2 V → V)
    {D Dminus T : ℕ} (x : V)
    (hlabel : ∀ e ∈ exceptionalEdges C H, s(u e, v e) = e)
    (hD : (incident (exceptionalEdges C H) x).card ≤ D)
    (hDminus : (incident (C.graph.edgeFinset \ H.graph.edgeFinset) x).card ≤ Dminus)
    (hcap : ((exceptionalEdges C H).filter (fun e => z e = x)).card ≤ T) :
    (incident (deletedReferenceEdges C H (usedSides (exceptionalEdges C H) u v z)) x).card ≤
      Dminus + D + 2 * T := by
  have hs := usedSides_incident_le (exceptionalEdges C H) u v z x hlabel
  simp only [deletedReferenceEdges, incident, filter_union]
  have hu := card_union_le (incident (C.graph.edgeFinset \ H.graph.edgeFinset) x)
    (incident (usedSides (exceptionalEdges C H) u v z) x)
  change (incident (C.graph.edgeFinset \ H.graph.edgeFinset) x ∪
    incident (usedSides (exceptionalEdges C H) u v z) x).card ≤ _
  omega

#print axioms residual_density
#print axioms reference_deletion_incident_le

end DLP.PaperC.SlackTransfer
