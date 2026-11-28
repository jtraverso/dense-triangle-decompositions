module

public import R16DeterministicCover
public import R16IntegralCompletion
public import R11PhysicalReserveCover

@[expose] public section

namespace DLP.Round16
open Finset TypedTriangle Round11

noncomputable section
open Classical

/-- Complete a fixed-tolerance packing with a deterministic
cover-down and a lattice-compatible omniabsorber. -/
theorem complete_integral_packing {V I : Type*} [Fintype V] [Nonempty V]
    (H : Host V I) (types : Set (Multiset I)) (X A : Finset (Sym2 V))
    (hX : X ⊆ edges H) (hA : A ⊆ edges H) (hXA : Disjoint X A)
    (P : Finset (Finset V)) (hP : IsPacking H types P)
    (hPS : P.biUnion triEdges ⊆ edges H \ (X ∪ A))
    (D K : ℕ) (hK : 16 ≤ K) (hKn : K ≤ Fintype.card V) (hKD : 64 * Fintype.card V * D ≤ K^2)
    (hdeg : ∀ w, (((edges H \ (X ∪ A)) \ P.biUnion triEdges).filter (fun e => w ∈ e)).card ≤ D)
    (hcandidates : ∀ u v, H.G.Adj u v → K ≤ ((univ : Finset V).filter fun w =>
      w ≠ u ∧ w ≠ v ∧ reserveSides u v w ⊆ X ∧ IsAllowed H types ({u,v,w} : Finset V)).card)
    (habsorb : ∀ R ⊆ X, IsPhysical H types R → ∃ tail, IsDecomposition H types (A ∪ R) tail) :
    (∃ S, IsDecomposition H types (edges H) S) ↔ IsPhysical H types (edges H) := by
  let J := edges H \ (X ∪ A)
  let L := J \ P.biUnion triEdges
  have hpack : IsDecomposition H types (P.biUnion triEdges) P := ⟨hP.1,hP.2,rfl⟩
  have hXL : Disjoint X L := sdiff_disjoint.symm.mono subset_union_left sdiff_subset
  have hlabel (e : Sym2 V) : ∃ u v : V, s(u,v) = e := by
    induction e using Sym2.ind with
    | _ u v => exact ⟨u,v,rfl⟩
  choose u v huv using hlabel
  have hadj (e : Sym2 V) (he : e ∈ L) : H.G.Adj (u e) (v e) := by
    have he' : e ∈ edges H := mem_sdiff.mp (mem_sdiff.mp he).1 |>.1
    rw [← huv e] at he'
    unfold TypedTriangle.edges at he'
    exact (mem_filter.mp he').2
  let candidate (e : Sym2 V) := (univ : Finset V).filter fun w =>
    w ≠ u e ∧ w ≠ v e ∧ reserveSides (u e) (v e) w ⊆ X ∧
      IsAllowed H types ({u e,v e,w} : Finset V)
  have hc (e : Sym2 V) (he : e ∈ L) : K ≤ (candidate e).card := hcandidates _ _ (hadj e he)
  have hs (e : Sym2 V) (_ : e ∈ L) (w : V) (hw : w ∈ candidate e) :=
    (mem_filter.mp hw).2
  obtain ⟨z,hz,hdis⟩ := deterministic_reserve_cover X L hXL u v (fun e _ => huv e)
    (fun e he => (hadj e he).ne) candidate D K hK hKn hKD hdeg hc
    (fun e he w hw => let h := hs e he w hw; ⟨h.1,h.2.1,h.2.2.1⟩)
  obtain ⟨Y,hY,F,hF,_⟩ := physical_reserve_cover_of_apices H types X L hXL u v
    (fun e _ => huv e) (fun e he => (hadj e he).ne) candidate hs z hz hdis
  have hsep : Disjoint (P.biUnion triEdges) (L ∪ Y) := disjoint_union_right.mpr
    ⟨sdiff_disjoint.symm, (sdiff_disjoint : Disjoint J (X ∪ A)).mono hPS (hY.trans subset_union_left)⟩
  have heq : P.biUnion triEdges ∪ (L ∪ Y) = J ∪ Y := by
    rw [← union_assoc,union_comm (P.biUnion triEdges) L,sdiff_union_of_subset hPS]
  exact integral_completion H types X A Y hX hA hXA hY (heq ▸ hpack.union hF hsep) habsorb

end
end DLP.Round16

#print axioms DLP.Round16.complete_integral_packing
