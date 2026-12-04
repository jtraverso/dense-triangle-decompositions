module

public import TriangleIncidence

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V]

/-- An induced path on three vertices is recorded by its vertex set. -/
def inducedThreePaths (G : SimpleGraph V) (U : Finset V) : Finset (Finset V) :=
  (U.powersetCard 3).filter fun T => (presentTripleEdges G T).card = 2

/-- The closed neighborhood of a pivot in the current vertex set. -/
def pivotBlock (G : SimpleGraph V) (U : Finset V) (p : V) : Finset V :=
  U.filter fun u => u = p ∨ G.Adj p u

/-- Present edges between two disjoint sets, counted once. -/
def edgesBetween (G : SimpleGraph V) (S R : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v ∈ R, e = s(u, v)

/-- Pairs changed when the closed neighborhood becomes a clique block. -/
def pivotEditPairs (G : SimpleGraph V) (U : Finset V) (p : V) : Finset (Sym2 V) :=
  let S := pivotBlock G U p
  (triEdges S \ G.edgeFinset) ∪ edgesBetween G S (U \ S)

theorem inducedThreePaths_mono (G : SimpleGraph V) {U W : Finset V} (hUW : U ⊆ W) :
    inducedThreePaths G U ⊆ inducedThreePaths G W := by
  intro T hT
  obtain ⟨hu, he⟩ := mem_filter.mp hT
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hu
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans hUW, hcard⟩, he⟩

private theorem path_triple_mem (G : SimpleGraph V) (U : Finset V) {a b d : V}
    (ha : a ∈ U) (hb : b ∈ U) (hd : d ∈ U)
    (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d) (hno : ¬G.Adj a d) :
    ({a, b, d} : Finset V) ∈ inducedThreePaths G U := by
  have hedges : presentTripleEdges G ({a,b,d} : Finset V) = {s(a,b), s(b,d)} := by
    ext e
    rw [mem_presentTripleEdges, Trades.triEdges_triple hab.ne had hbd.ne]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨he, hp⟩
      rcases he with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (hno (G.mem_edgeSet.mp (mem_edgeFinset.mp hp)))
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)⟩
      · exact ⟨Or.inr (Or.inr rfl), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hbd)⟩
  have hne : s(a,b) ≠ s(b,d) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact hab.ne h.1
    · exact had h.1
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨by simp [insert_subset_iff, ha, hb, hd], card_triple_eq_three_iff.mpr ⟨hab.ne, had, hbd.ne⟩⟩,
    by rw [hedges, card_pair hne]⟩

omit [Fintype V] in
private theorem sym2_toFinset_inj : Function.Injective (Sym2.toFinset : Sym2 V → Finset V) := by
  intro e f h
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ u v =>
      simp only [Sym2.toFinset_mk_eq] at h
      have ha : a ∈ ({u,v} : Finset V) := h ▸ (by simp : a ∈ ({a,b} : Finset V))
      have hb : b ∈ ({u,v} : Finset V) := h ▸ (by simp : b ∈ ({a,b} : Finset V))
      have hu : u ∈ ({a,b} : Finset V) := h.symm ▸ (by simp : u ∈ ({u,v} : Finset V))
      have hv : v ∈ ({a,b} : Finset V) := h.symm ▸ (by simp : v ∈ ({u,v} : Finset V))
      simp only [mem_insert, mem_singleton] at ha hb hu hv
      exact Sym2.eq_iff.mpr (by grind)

/-- Every pair changed at a pivot has a distinct induced path through
the pivot as a witness. -/
theorem pivot_edit_count_le_paths (G : SimpleGraph V) (U : Finset V) {p : V} (hp : p ∈ U) :
    (pivotEditPairs G U p).card ≤ ((inducedThreePaths G U).filter (fun T => p ∈ T)).card := by
  let f (e : Sym2 V) := insert p e.toFinset
  have hmap : Set.MapsTo f (pivotEditPairs G U p)
      ((inducedThreePaths G U).filter (fun T => p ∈ T)) := by
    intro e he
    apply mem_filter.mpr
    refine ⟨?_, mem_insert_self _ _⟩
    rcases mem_union.mp he with hin | hout
    · induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨ht, hg⟩ := mem_sdiff.mp hin
        obtain ⟨hu, hv, huv⟩ := mem_triEdges.mp ht
        have hna : ¬G.Adj u v := fun h => hg (mem_edgeFinset.mpr (G.mem_edgeSet.mpr h))
        have hp_u : u ≠ p := by
          intro h
          subst u
          rcases (mem_filter.mp hv).2 with ht | ht
          · exact huv ht.symm
          · exact hna ht
        have hp_v : v ≠ p := by
          intro h
          subst v
          rcases (mem_filter.mp hu).2 with ht | ht
          · exact huv ht
          · exact hna ht.symm
        have hpu := (mem_filter.mp hu).2.resolve_left hp_u
        have hpv := (mem_filter.mp hv).2.resolve_left hp_v
        dsimp [f]
        rw [Sym2.toFinset_mk_eq, insert_comm p u]
        exact path_triple_mem G U (mem_filter.mp hu).1 hp (mem_filter.mp hv).1 hpu.symm hpv huv hna
    · obtain ⟨hg, u, hu, v, hv, rfl⟩ := mem_filter.mp hout
      have huv := G.mem_edgeSet.mp (mem_edgeFinset.mp hg)
      obtain ⟨hvU, hvS⟩ := mem_sdiff.mp hv
      have hnv : v ≠ p := fun h => hvS (mem_filter.mpr ⟨hvU, Or.inl h⟩)
      have hpv : ¬G.Adj p v := fun h => hvS (mem_filter.mpr ⟨hvU, Or.inr h⟩)
      have hnu : u ≠ p := fun heq => hpv (heq ▸ huv)
      have hpu := (mem_filter.mp hu).2.resolve_left hnu
      dsimp [f]
      rw [Sym2.toFinset_mk_eq]
      exact path_triple_mem G U hp (mem_filter.mp hu).1 hvU hpu huv hnv.symm hpv
  apply card_le_card_of_injOn f hmap
  have hpout (e : Sym2 V) (he : e ∈ pivotEditPairs G U p) : p ∉ e.toFinset := by
    intro hm
    have hp₃ := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp (hmap he)).1).1).2
    change (insert p e.toFinset).card = 3 at hp₃
    rw [insert_eq_of_mem hm, Sym2.card_toFinset] at hp₃
    split at hp₃ <;> omega
  intro e he f' hf heq
  apply sym2_toFinset_inj
  have hg := congrArg (fun T : Finset V => T.erase p) heq
  simpa only [f, erase_insert (hpout e he), erase_insert (hpout f' hf)] using hg

#print axioms pivot_edit_count_le_paths

end
end DLP.PaperC
