module

public import PublishedLeeInputs
public import PublishedLeeAbsorberAssembly
public import RequestProject.TypedTriangle.NativeSeedNibble

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical TypedTriangle

variable {V : Type} [Fintype V]

/-- Restrict the complex to the supplied graph and retain all its available faces. -/
def restrictGraph (C : Complex V) (G : SimpleGraph V) : Complex V where
  graph := G
  faces := C.faces.filter (G.IsNClique 3)
  face_valid _ h := (mem_filter.mp h).2

theorem restrictGraph_link_lower (C : Complex V) (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    let R := restrictGraph C G
    ((C.link u v).card : ℝ) - (C.nbrs u \ R.nbrs u).card - (C.nbrs v \ R.nbrs v).card ≤
      ((R.link u v).card : ℝ) := by
  dsimp only
  let R := restrictGraph C G
  let A := C.nbrs u \ R.nbrs u
  let B := C.nbrs v \ R.nbrs v
  have h : R.link u v = (C.link u v \ A) \ B := by
    ext w
    simp only [Complex.mem_link, mem_sdiff, Complex.Tri]
    change {u,v,w} ∈ C.faces.filter _ ↔ _
    rw [mem_filter, SimpleGraph.is3Clique_triple_iff]
    constructor
    · rintro ⟨hw, _, huw, hvw⟩
      exact ⟨⟨hw, fun hA => (mem_sdiff.mp hA).2 (R.mem_nbrs.mpr huw)⟩,
        fun hB => (mem_sdiff.mp hB).2 (R.mem_nbrs.mpr hvw)⟩
    · rintro ⟨⟨hw, hA⟩, hB⟩
      have hg := C.tri_adj (show C.Tri u v w from hw)
      refine ⟨hw, huv, R.mem_nbrs.mp ?_, R.mem_nbrs.mp ?_⟩
      · by_contra! hmiss
        exact hA (mem_sdiff.mpr ⟨C.mem_nbrs.mpr hg.2.1,hmiss⟩)
      · by_contra! hmiss
        exact hB (mem_sdiff.mpr ⟨C.mem_nbrs.mpr hg.2.2,hmiss⟩)
  rw [show (restrictGraph C G).link u v = _ from h]
  linarith only [card_sdiff_lower (C.link u v) A, card_sdiff_lower (C.link u v \ A) B]

/-- A uniform fixed-tolerance packing for the near-complete graph at the start of
a homogeneous cover-down step. The surviving degree is bounded at every vertex. -/
theorem near_complete_cover_packing {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (C : Complex V), N ≤ Fintype.card V →
      (∀ v, (199/200 : ℝ) * C.order ≤ C.degree v) →
      (∀ u v, C.graph.Adj u v → (3/4 : ℝ) * C.order ≤ ((C.link u v).card : ℝ)) →
      ∃ P : Finset (Finset V), IsPacking (DLP.TypedEncoding.host C) (DLP.TypedEncoding.types C) P ∧
        ∀ v, (((edges (DLP.TypedEncoding.host C) \ P.biUnion triEdges).filter (fun e => v ∈ e)).card : ℝ)
          ≤ η * C.order := by
  obtain ⟨N, hN⟩ := NativeNibble.packing_of_diffuse_seed 180 η (by norm_num) hη hη1
  refine ⟨max 1 N, ?_⟩
  intro V _ C hn hdeg hlink
  have hnpos : 0 < Fintype.card V := (le_max_left 1 N).trans hn
  have hd : C.Dense (1/200) (1/4) := by
    constructor
    · intro v
      convert hdeg v using 1 <;> norm_num
    · intro u v huv
      have heq : ((C.missing u v).card : ℝ) + (C.link u v).card = (C.common u v).card := by
        exact_mod_cast C.missing_card_add_link u v
      linarith only [heq, common_card_le C huv, hlink u v huv]
  obtain ⟨μ, _, _, hb, hc⟩ := Optimized.exists_diffuse_fractional_weights C hd
    (by norm_num) (by norm_num) (show 0 < (1/20 : ℝ) by norm_num) (by norm_num) hnpos
    (by norm_num [OptimizedAnalytic.alpha, OptimizedAnalytic.beta])
  have hs := DLP.TypedEncoding.seed_of_weights C 180 μ (by norm_num at hb ⊢; exact hb) hc
  obtain ⟨P, _, hP, hleave⟩ := hN _ _ μ ((le_max_right 1 N).trans hn) hs
  exact ⟨P, hP, hleave⟩

/-- Deleting the reserve preserves all edges internal to the protected layer
and lowers the degree into any vertex set by at most the reserve's support bound. -/
theorem delete_reserve_degree (C : Complex V) (A : Finset (Sym2 V)) (W T : Finset V)
    (hW : edgesWithin A W) (hT : edgesMeetOutside A T) :
    let R := restrictGraph C (C.graph.deleteEdges (A : Set (Sym2 V)))
    (∀ u ∈ T, ∀ v ∈ T, C.graph.Adj u v → R.graph.Adj u v) ∧
    ∀ v S, (((C.nbrs v) ∩ S).card : ℝ) - W.card ≤ (((R.nbrs v) ∩ S).card : ℝ) := by
  dsimp only
  constructor
  · intro u hu v hv huv
    change (C.graph.deleteEdges (A : Set (Sym2 V))).Adj u v
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨huv, ?_⟩
    intro ha
    obtain ⟨w, hw, hnot⟩ := hT _ ha
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hnot hu
    · exact hnot hv
  · intro v S
    let R := restrictGraph C (C.graph.deleteEdges (A : Set (Sym2 V)))
    have hsub : (C.nbrs v ∩ S) \ W ⊆ R.nbrs v ∩ S := by
      intro w hw
      obtain ⟨hvw, hS⟩ := mem_inter.mp (mem_sdiff.mp hw).1
      refine mem_inter.mpr ⟨R.mem_nbrs.mpr ?_, hS⟩
      change (C.graph.deleteEdges (A : Set (Sym2 V))).Adj v w
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨C.mem_nbrs.mp hvw, fun ha => (mem_sdiff.mp hw).2 (hW _ ha w (Sym2.mem_mk_right v w))⟩
    exact (card_sdiff_lower (C.nbrs v ∩ S) W).trans (by exact_mod_cast card_le_card hsub)

end DLP.Published.Lee

#print axioms DLP.Published.Lee.restrictGraph_link_lower
#print axioms DLP.Published.Lee.near_complete_cover_packing
#print axioms DLP.Published.Lee.delete_reserve_degree
