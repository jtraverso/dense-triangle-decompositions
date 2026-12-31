module

public import R11ReserveCompletion
public import R16IntegralCompletion
public import DLP.TypedEncoding

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

/-- R14's signed-lattice withdrawal for the unused part of the reserve
of a greedy prefix. The basal absorber is subtracted in the original host. -/
theorem compatible_leftover_of_paid_reserve {V I : Type*} [Fintype V]
    (H : Host V I) (types : Set (Multiset I)) (X A Y : Finset (Sym2 V))
    (hX : X ⊆ edges H) (hA : A ⊆ edges H) (hXA : Disjoint X A) (hYX : Y ⊆ X)
    (hfull : IsPhysical H types (edges H)) {used basal : Finset (Finset V)}
    (hused : IsDecomposition H types ((edges H \ (X ∪ A)) ∪ Y) used)
    (hbasal : IsDecomposition H types A basal) :
    IsPhysical H types (X \ Y) := by
  let B := (edges H \ (X ∪ A)) ∪ Y
  have hB : B ⊆ edges H := union_subset sdiff_subset (hYX.trans hX)
  have hBA : Disjoint B A := disjoint_union_left.mpr
    ⟨sdiff_disjoint.mono_right subset_union_right,hXA.mono_left hYX⟩
  have hrem : edges H \ (B ∪ A) = X \ Y := by
    ext e
    simp only [B,mem_sdiff,mem_union]
    constructor
    · rintro ⟨he,hn⟩
      have hna : e ∉ A := fun ha => hn (Or.inr ha)
      have hny : e ∉ Y := fun hy => hn (Or.inl (Or.inr hy))
      have hx : e ∈ X := by
        by_contra hx
        exact hn (Or.inl (Or.inl ⟨he,fun h => h.elim hx hna⟩))
      exact ⟨hx,hny⟩
    · rintro ⟨hx,hny⟩
      exact ⟨hX hx,fun h => h.elim (fun hz => hz.elim (fun hk => hk.2 (Or.inl hx)) hny)
        (Finset.disjoint_left.mp hXA hx)⟩
  rw [← hrem]
  exact isPhysical_sdiff_of_decomposition hfull (hused.union hbasal hBA) (union_subset hB hA)

/-- R14's completion step for Paper B, using the LLL cover and the
fixed A-mode for every compatible leftover, with literal readback. -/
theorem complete_compatible_prefix {V : Type*} [Fintype V] [Nonempty V] (C : Complex V)
    (X A L : Finset (Sym2 V)) (pre : Finset (Finset V)) (D K : ℕ)
    (hX : X ⊆ edges (TypedEncoding.host C)) (hA : A ⊆ edges (TypedEncoding.host C)) (hXA : Disjoint X A)
    (hfull : IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) (edges (TypedEncoding.host C)))
    (hK : 0 < K) (hKD : 32*D ≤ K) (hdeg : ∀ a : V, (L.filter (fun f => a ∈ f)).card ≤ D)
    (hcand : ∀ u v, C.graph.Adj u v → K ≤ ((C.link u v).filter (fun z => reserveSides u v z ⊆ X)).card)
    (habsorb : ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
      ∃ tail, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) tail) :
    let E := edges (TypedEncoding.host C)
    let F := E \ (X ∪ A)
    L ⊆ F →
    IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (F \ L) pre →
    ∃ all, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) E all ∧
      (all.image triEdges).filter (· ⊆ F) = pre.image triEdges := by
  intro E F hLF hpre
  have hXF : Disjoint X F := sdiff_disjoint.symm.mono_left subset_union_left
  have hAF : Disjoint A F := sdiff_disjoint.symm.mono_left subset_union_right
  have hlabel (e : Sym2 V) : ∃ u v : V, s(u,v) = e := by
    induction e using Sym2.ind with
    | _ u v => exact ⟨u,v,rfl⟩
  choose u v huv using hlabel
  have hadj (e : Sym2 V) (he : e ∈ L) : C.graph.Adj (u e) (v e) := by
    have he' : e ∈ E := (mem_sdiff.mp (hLF he)).1
    rw [← huv e] at he'
    exact (mem_filter.mp he').2
  let candidate (e : Sym2 V) := (C.link (u e) (v e)).filter (fun z => reserveSides (u e) (v e) z ⊆ X)
  have hc (e : Sym2 V) (he : e ∈ L) : K ≤ (candidate e).card := hcand _ _ (hadj e he)
  have hs (e : Sym2 V) (_ : e ∈ L) (z : V) (hz : z ∈ candidate e) :
      z ≠ u e ∧ z ≠ v e ∧ reserveSides (u e) (v e) z ⊆ X ∧
        IsAllowed (TypedEncoding.host C) (TypedEncoding.types C) ({u e,v e,z} : Finset V) := by
    obtain ⟨hz,hXz⟩ := mem_filter.mp hz
    have hf := C.mem_link.mp hz
    have hn := C.tri_ne hf
    exact ⟨hn.2.1.symm,hn.2.2.symm,hXz,(TypedEncoding.isAllowed_iff C _).mpr hf⟩
  obtain ⟨basal,hbasal⟩ := habsorb ∅ (empty_subset _) (isPhysical_empty _ _)
  rw [union_empty] at hbasal
  have habsorb' (Y : Finset (Sym2 V)) (hYX : Y ⊆ X) (U : Finset (Finset V))
      (hU : IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (F ∪ Y) U) :
      ∃ tail, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ (X \ Y)) tail :=
    habsorb (X \ Y) sdiff_subset
      (compatible_leftover_of_paid_reserve _ _ X A Y hX hA hXA hYX hfull hU hbasal)
  obtain ⟨all,hAll,hRead⟩ := complete_prefix_with_reserve (TypedEncoding.host C) (TypedEncoding.types C)
    F X A L pre hLF hXF hAF hXA.symm hpre u v (fun e _ => huv e) (fun e he => (hadj e he).ne)
    candidate D K hK hKD hdeg hc hs habsorb'
  have hUnion : F ∪ X ∪ A = E := by
    rw [union_assoc,sdiff_union_of_subset (union_subset hX hA)]
  exact ⟨all,hUnion ▸ hAll,hRead⟩

end
end DLP.Round11

#print axioms DLP.Round11.compatible_leftover_of_paid_reserve
#print axioms DLP.Round11.complete_compatible_prefix
