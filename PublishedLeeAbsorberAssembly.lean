module

public import PublishedLeePhysical

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical TypedTriangle

variable {V I : Type}

def edgesWithin (E : Finset (Sym2 V)) (W : Finset V) : Prop :=
  ∀ e ∈ E, ∀ v ∈ e, v ∈ W

def edgesMeetOutside (E : Finset (Sym2 V)) (W : Finset V) : Prop :=
  ∀ e ∈ E, ∃ v ∈ e, v ∉ W

theorem edgesWithin.disjoint_of_meetsOutside {E E' : Finset (Sym2 V)} {W : Finset V}
    (h : edgesWithin E W) (h' : edgesMeetOutside E' W) : Disjoint E E' := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨v, hv, hn⟩ := h' e he'
  exact hn (h e he v hv)

theorem edgesWithin.mono {E E' : Finset (Sym2 V)} {W W' : Finset V}
    (h : edgesWithin E W) (hE : E' ⊆ E) (hW : W ⊆ W') : edgesWithin E' W' :=
  fun e he v hv => hW (h e (hE he) v hv)

theorem edgesWithin.union {E E' : Finset (Sym2 V)} {W : Finset V}
    (h : edgesWithin E W) (h' : edgesWithin E' W) : edgesWithin (E ∪ E') W := by
  intro e he v hv
  exact (mem_union.mp he).elim (fun he => h e he v hv) (fun he => h' e he v hv)

theorem edgesMeetOutside.mono {E E' : Finset (Sym2 V)} {W W' : Finset V}
    (h : edgesMeetOutside E W) (hE : E' ⊆ E) (hW : W' ⊆ W) : edgesMeetOutside E' W' := by
  intro e he
  obtain ⟨v, hv, hn⟩ := h e (hE he)
  exact ⟨v, hv, fun h => hn (hW h)⟩

theorem edgesWithin.embedded {A : Type} {E : Finset (Sym2 A)} (f : A ↪ V)
    {W : Finset V} (h : ∀ a, f a ∈ W) : edgesWithin (DLP.Trades.embeddedEdges f E) W := by
  intro e he v hv
  obtain ⟨d, _, rfl⟩ := mem_image.mp he
  obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hv
  exact h a

theorem edgesMeetOutside.embedded {A : Type} {E : Finset (Sym2 A)} (f : A ↪ V)
    {W : Finset V} (h : ∀ a, f a ∉ W) : edgesMeetOutside (DLP.Trades.embeddedEdges f E) W := by
  intro e he
  obtain ⟨d, _, rfl⟩ := mem_image.mp he
  induction d using Sym2.ind with
  | _ a b => exact ⟨f a, by simp, h a⟩

/-- Successive placements are edge-disjoint when each new edge meets a vertex
outside the previous reserve and all its vertices lie in the updated reserve. -/
theorem successive_edges_disjoint {k : ℕ} (W : Fin (k+1) → Finset V)
    (E : Fin k → Finset (Sym2 V)) (hW : Monotone W)
    (hIn : ∀ i : Fin k, edgesWithin (E i) (W i.succ))
    (hOut : ∀ i : Fin k, edgesMeetOutside (E i) (W i.castSucc)) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint E := by
  have h (i j : Fin k) (hij : i < j) : Disjoint (E i) (E j) := by
    have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact hij
    exact ((hIn i).mono subset_rfl (hW hle)).disjoint_of_meetsOutside (hOut j)
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact h i j hij
  · exact (h j i hji).symm

/-- The four transformers of Lee's construction assemble into an absorber.
The terminal boundary has a physical decomposition. -/
theorem absorb_chain4 [Fintype V] {H : Host V I} {F : Set (Multiset I)}
    (P : Fin 5 → Finset (Sym2 V)) (J : Fin 4 → Finset (Sym2 V))
    (hP : (Set.univ : Set (Fin 5)).PairwiseDisjoint P)
    (hJ : (Set.univ : Set (Fin 4)).PairwiseDisjoint J)
    (hJP : ∀ i j, Disjoint (J i) (P j))
    (hT : ∀ i : Fin 4, IsTransformer H F (J i) (P i.castSucc) (P i.succ))
    (hB : ∃ D, IsDecomposition H F (P 4) D) :
    IsAbsorber H F ((((((J 0 ∪ P 1) ∪ J 1) ∪ P 2) ∪ J 2) ∪ P 3) ∪ J 3 ∪ P 4) (P 0) := by
  have pdis {i j : Fin 5} (h : i ≠ j) := hP (Set.mem_univ i) (Set.mem_univ j) h
  have jdis {i j : Fin 4} (h : i ≠ j) := hJ (Set.mem_univ i) (Set.mem_univ j) h
  have t0 : IsTransformer H F (J 0) (P 0) (P 1) := hT 0
  have t1 : IsTransformer H F (J 1) (P 1) (P 2) := hT 1
  have t2 : IsTransformer H F (J 2) (P 2) (P 3) := hT 2
  have t3 : IsTransformer H F (J 3) (P 3) (P 4) := hT 3
  have h01 := t0.compose t1 (jdis (by decide)) (hJP 0 2) (hJP 1 0) (pdis (by decide)) (pdis (by decide))
  have h02 := h01.compose t2
    (by simp only [disjoint_union_left]; exact ⟨⟨jdis (by decide), (hJP 2 1).symm⟩, jdis (by decide)⟩)
    (by simp only [disjoint_union_left]; exact ⟨⟨hJP 0 3, pdis (by decide)⟩, hJP 1 3⟩)
    (hJP 2 0) (pdis (by decide)) (pdis (by decide))
  have h03 := h02.compose t3
    (by
      simp only [disjoint_union_left]
      exact ⟨⟨⟨⟨jdis (by decide), (hJP 3 1).symm⟩, jdis (by decide)⟩, (hJP 3 2).symm⟩, jdis (by decide)⟩)
    (by
      simp only [disjoint_union_left]
      exact ⟨⟨⟨⟨hJP 0 4, pdis (by decide)⟩, hJP 1 4⟩, pdis (by decide)⟩, hJP 2 4⟩)
    (hJP 3 0) (pdis (by decide)) (pdis (by decide))
  exact Transformer.absorb_decomposable_boundary h03 (pdis (by decide)) hB

end DLP.Published.Lee

#print axioms DLP.Published.Lee.absorb_chain4
#print axioms DLP.Published.Lee.successive_edges_disjoint
