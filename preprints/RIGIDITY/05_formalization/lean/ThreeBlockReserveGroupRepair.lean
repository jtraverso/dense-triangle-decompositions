import ThreeBlockReserveGroupPairWindows
import ThreeBlockReserveCommonCorrection

namespace DLP.PaperC

open Finset
open scoped Classical NNReal

noncomputable section

variable {V C L : Type*} [Fintype V] [Fintype C] [LinearOrder C]
variable {cell : V → C} {pairs : Finset (C × C)}

namespace ReserveGroupLedger

variable (G : ReserveGroupLedger cell pairs L)

abbrev Assignments :=
  ∀ p : pairs, ReserveFibre cell p.1.1 → ReserveFibre cell p.1.2 → Option (G.pair p).labels

def assembled (A : G.Assignments) (u v : V) : Option L :=
  if h : (cell u,cell v) ∈ pairs then (A ⟨_,h⟩ ⟨u,rfl⟩ ⟨v,rfl⟩).map Subtype.val
  else if h : (cell v,cell u) ∈ pairs then (A ⟨_,h⟩ ⟨v,rfl⟩ ⟨u,rfl⟩).map Subtype.val
  else none

theorem assembled_symm (A : G.Assignments) (u v : V) : G.assembled A u v = G.assembled A v u := by
  unfold assembled
  by_cases h : (cell u,cell v) ∈ pairs
  · have hf : (cell v,cell u) ∉ pairs := fun h' =>
      (G.ordered _ h).asymm (G.ordered _ h')
    simp only [dif_pos h,dif_neg hf]
  · by_cases hf : (cell v,cell u) ∈ pairs <;> simp [h,hf]

theorem assembled_fibre (A : G.Assignments)
    (p : pairs) (r : ReserveFibre cell p.1.1) (c : ReserveFibre cell p.1.2) :
    G.assembled A r.1 c.1 = (A p r c).map Subtype.val := by
  rcases p with ⟨⟨x,y⟩,hp⟩
  rcases r with ⟨u,hu⟩
  rcases c with ⟨v,hv⟩
  dsimp at hu hv
  subst x
  subst y
  simp only [assembled,dite_eq_left hp]

theorem assembled_support (fallback : L) (sample : ∀ e, G.edgeLabels fallback e)
    (A : G.Assignments) (n M : ℕ)
    (hA : ∀ p, ReservePairRepair (G.pair p) (G.seed fallback sample p) n M (A p))
    (u v : V) : (G.assembled A u v).isSome ↔ G.live u v := by
  unfold assembled live
  by_cases h : (cell u,cell v) ∈ pairs
  · rw [dif_pos h,dif_pos h]
    simpa only [Option.isSome_map,(hA ⟨_,h⟩).support] using
      (G.pair ⟨_,h⟩).table_support (G.seed fallback sample ⟨_,h⟩) ⟨u,rfl⟩ ⟨v,rfl⟩
  · rw [dif_neg h,dif_neg h]
    by_cases hf : (cell v,cell u) ∈ pairs
    · rw [dif_pos hf,dif_pos hf]
      simpa only [Option.isSome_map,(hA ⟨_,hf⟩).support] using
        (G.pair ⟨_,hf⟩).table_support (G.seed fallback sample ⟨_,hf⟩) ⟨v,rfl⟩ ⟨u,rfl⟩
    · simp [hf]

/-- Either orientation of a corrected pair gives the same edit cap
on the whole opposite cell. -/
theorem assembled_edits (fallback : L) (sample : ∀ e, G.edgeLabels fallback e)
    (A : G.Assignments) (n M : ℕ)
    (hA : ∀ p, ReservePairRepair (G.pair p) (G.seed fallback sample p) n M (A p))
    (u : V) (z : C) :
    ((reserveCellVertices cell z).filter
      (fun v => G.assembled A u v ≠ G.raw fallback sample u v)).card ≤ 2*(n/M) := by
  let S := (reserveCellVertices cell z).filter
    (fun v => G.assembled A u v ≠ G.raw fallback sample u v)
  change S.card ≤ _
  by_cases h : (cell u,z) ∈ pairs
  · let p : pairs := ⟨(cell u,z),h⟩
    let r : ReserveFibre cell p.1.1 := ⟨u,rfl⟩
    let T := univ.filter (fun c : ReserveFibre cell p.1.2 =>
      A p r c ≠ (G.pair p).raw (G.seed fallback sample p) r c)
    have hs : S ⊆ T.image Subtype.val := by
      intro v hv
      have hz : cell v = z := (mem_filter.mp (mem_filter.mp hv).1).2
      let c : ReserveFibre cell p.1.2 := ⟨v,hz⟩
      refine mem_image.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      have he : G.assembled A r.1 c.1 ≠ G.raw fallback sample r.1 c.1 := (mem_filter.mp hv).2
      rw [G.assembled_fibre A p r c,G.raw_fibre fallback sample p r c] at he
      exact fun hf => he (congrArg (Option.map Subtype.val) hf)
    exact (card_le_card hs).trans ((card_image_le (f := Subtype.val)).trans ((hA p).leftEdits r))
  · by_cases h' : (z,cell u) ∈ pairs
    · let p : pairs := ⟨(z,cell u),h'⟩
      let c : ReserveFibre cell p.1.2 := ⟨u,rfl⟩
      let T := univ.filter (fun r : ReserveFibre cell p.1.1 =>
        A p r c ≠ (G.pair p).raw (G.seed fallback sample p) r c)
      have hs : S ⊆ T.image Subtype.val := by
        intro v hv
        have hz : cell v = z := (mem_filter.mp (mem_filter.mp hv).1).2
        let r : ReserveFibre cell p.1.1 := ⟨v,hz⟩
        refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
        have he : G.assembled A c.1 r.1 ≠ G.raw fallback sample c.1 r.1 := (mem_filter.mp hv).2
        rw [G.assembled_symm A c.1 r.1,G.raw_symm fallback sample c.1 r.1,
          G.assembled_fibre A p r c,G.raw_fibre fallback sample p r c] at he
        exact fun hf => he (congrArg (Option.map Subtype.val) hf)
      exact (card_le_card hs).trans ((card_image_le (f := Subtype.val)).trans ((hA p).rightEdits c))
    · have hz : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hvz : cell v = z := (mem_filter.mp (mem_filter.mp hv).1).2
        exact (mem_filter.mp hv).2 (by simp [assembled,raw,live,hvz,h,h'])
      simp [hz]

end ReserveGroupLedger

#print axioms ReserveGroupLedger.assembled_support
#print axioms ReserveGroupLedger.assembled_edits

end

end DLP.PaperC
