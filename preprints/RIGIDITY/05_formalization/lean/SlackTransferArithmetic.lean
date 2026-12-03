module

public import SlackTransferPhysical
public import R14ModFourIndex
public import RequestProject.TypedTriangle.LinkRobust

@[expose] public section

open Finset TypedTriangle SimpleGraph DLP.Round11 DLP.Round15
open scoped Classical BigOperators

noncomputable section

namespace DLP.PaperC.SlackTransfer

variable {V : Type*} [Fintype V]

/-- Removing an actual triangle packing preserves the ordinary
divisibility conditions, now on any graph supporting the residual. -/
theorem ordinaryArithmetic_after_repair {I : Type*} (H : Host V I)
    (types : Set (Multiset I)) (G₀ : SimpleGraph V) {J K : Finset (Sym2 V)}
    {Q : Finset (Finset V)} (hQ : IsDecomposition H types K Q) (hK : K ⊆ J)
    (hres : J \ K ⊆ G₀.edgeFinset) (hJ : OrdinaryArithmetic H.G (ind J)) :
    OrdinaryArithmetic G₀ (ind (J \ K)) := by
  have hKspan : ind K ∈ DLP.Trades.faceLattice (H.G.cliqueFinset 3) := by
    rw [ind_eq_sum_of_decomposition hQ]
    apply Submodule.sum_mem
    intro S hS
    obtain ⟨hcard, hadj, _⟩ := hQ.1 S hS
    have hclique : H.G.IsNClique 3 S := ⟨fun _ hx _ hy hne => hadj _ hx _ hy hne, hcard⟩
    exact Submodule.subset_span ⟨S, mem_cliqueFinset_iff.mpr hclique, rfl⟩
  have hKam : OrdinaryArithmetic H.G (ind K) :=
    DLP.Round14.ordinary_span_arithmetic (⟨H.G, ∅, by simp⟩ : DLP.Complex V) hKspan
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact ite_eq_right fun hm => he (mem_edgeFinset.mp (hres hm))
  · intro x
    rw [ind_sdiff_of_subset hK]
    have hsub : signedEdgeDegree (ind J - ind K) x =
        signedEdgeDegree (ind J) x - signedEdgeDegree (ind K) x := by
      unfold signedEdgeDegree
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun e _ => by split <;> simp)
    rw [hsub]
    exact (hJ.2.1 x).sub (hKam.2.1 x)
  · rw [ind_sdiff_of_subset hK]
    simp only [Pi.sub_apply, sum_sub_distrib]
    exact dvd_sub hJ.2.2 hKam.2.2

omit [Fintype V] in
def modFourEdgeWeight (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : (↥G.edgeFinset → ℤ) →ₗ[ℤ] ZMod 4) (e : Sym2 V) : ZMod 4 :=
  p (fun a => ind {e} a.val)

omit [Fintype V] in
theorem sum_modFourEdgeWeight (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : (↥G.edgeFinset → ℤ) →ₗ[ℤ] ZMod 4) (R : Finset (Sym2 V)) :
    (∑ e ∈ R, modFourEdgeWeight G p e) = p (fun a => ind R a.val) := by
  simp only [modFourEdgeWeight, ← map_sum]
  congr 1
  funext a
  simp [ind, eq_comm]

/-- The evenness assumption for the two-choice repair is supplied by
the reference representative on the ordinary lattice. -/
theorem residualCharge_even_of_reference_character {I : Type*} (H : Host V I)
    (types : Set (Multiset I)) (G₀ : SimpleGraph V) (J F : Finset (Sym2 V))
    (hJF : Disjoint J F) (hJ₀ : J ⊆ G₀.edgeFinset) (u v z : Sym2 V → V)
    (hinside : usedSides F u v z ⊆ J)
    (hfull : OrdinaryArithmetic H.G (ind (J ∪ F)))
    (hQ : IsDecomposition H types (F ∪ usedSides F u v z) (repairFaces F u v z))
    (p : (↥G₀.edgeFinset → ℤ) →ₗ[ℤ] ZMod 4)
    (heven : ∀ g, OrdinaryArithmetic G₀ g →
      p (fun a => g a.val) = 0 ∨ p (fun a => g a.val) = 2) :
    residualCharge J F u v z (modFourEdgeWeight G₀ p) = 0 ∨
      residualCharge J F u v z (modFourEdgeWeight G₀ p) = 2 := by
  have hK : F ∪ usedSides F u v z ⊆ J ∪ F :=
    union_subset subset_union_right (hinside.trans subset_union_left)
  have hEq := repair_residual_edges J F hJF u v z
  have hsub : (J ∪ F) \ (F ∪ usedSides F u v z) ⊆ G₀.edgeFinset := by
    rw [hEq]
    exact sdiff_subset.trans hJ₀
  have harith := ordinaryArithmetic_after_repair H types G₀ hQ hK hsub hfull
  rw [hEq] at harith
  simpa only [residualCharge, sum_modFourEdgeWeight] using heven _ harith

/-- The modular choice gives a physical capped repair whose residual
lies in the zero class of the original representative. -/
theorem physical_repair_with_zero_character [Nonempty V] {I : Type*}
    (H : Host V I) (types : Set (Multiset I)) (G₀ : SimpleGraph V) (J F : Finset (Sym2 V))
    (hJF : Disjoint J F) (hJ₀ : J ⊆ G₀.edgeFinset) (u v : Sym2 V → V)
    (candidate : Sym2 V → Finset V) {D T K : ℕ} (hT : 0 < T)
    (hlabel : ∀ e ∈ F, s(u e, v e) = e) (hne : ∀ e ∈ F, u e ≠ v e)
    (hdeg : ∀ a, (incident F a).card ≤ D) (hbudget : F.card / T + 2 * D + 4 * T < K)
    (hcand : ∀ e ∈ F, K ≤ (candidate e).card)
    (hgeom : ∀ e ∈ F, ∀ w ∈ candidate e, w ≠ u e ∧ w ≠ v e ∧
      reserveSides (u e) (v e) w ⊆ J ∧ IsAllowed H types ({u e, v e, w} : Finset V))
    (hfull : OrdinaryArithmetic H.G (ind (J ∪ F)))
    (p : (↥G₀.edgeFinset → ℤ) →ₗ[ℤ] ZMod 4)
    (heven : ∀ g, OrdinaryArithmetic G₀ g →
      p (fun a => g a.val) = 0 ∨ p (fun a => g a.val) = 2)
    {f : Sym2 V} (hf : f ∈ F) (r₀ r₁ : ZMod 4) (hr : r₁ - r₀ = 2)
    (h₀ : K ≤ ((candidate f).filter (fun w =>
      modFourEdgeWeight G₀ p s(u f, w) + modFourEdgeWeight G₀ p s(v f, w) = r₀)).card)
    (h₁ : K ≤ ((candidate f).filter (fun w =>
      modFourEdgeWeight G₀ p s(u f, w) + modFourEdgeWeight G₀ p s(v f, w) = r₁)).card) :
    ∃ z, CappedRepair F u v candidate T z ∧
      IsDecomposition H types (F ∪ usedSides F u v z) (repairFaces F u v z) ∧
      p (fun a => ind (J \ usedSides F u v z) a.val) = 0 := by
  have hside (e : Sym2 V) (he : e ∈ F) (w : V) (hw : w ∈ candidate e) :
      reserveSides (u e) (v e) w ⊆ J := (hgeom e he w hw).2.2.1
  have hpack (z : Sym2 V → V) (hz : CappedRepair F u v candidate T z) :=
    isDecomposition_repairFaces H types J F hJF u v z candidate hz hlabel hne hgeom
  have hsub (z : Sym2 V → V) (hz : CappedRepair F u v candidate T z) :
      usedSides F u v z ⊆ J := by
    intro a ha
    obtain ⟨e, he, ham⟩ := mem_biUnion.mp ha
    exact hside e he (z e) (hz.eligible e he) ham
  obtain ⟨z, hz, hzero⟩ := capped_repair_zero_residual J F u v candidate hT hlabel hdeg
    hbudget hcand hside hf (hne f hf) (modFourEdgeWeight G₀ p) r₀ r₁ hr h₀ h₁
    (fun z hz => residualCharge_even_of_reference_character H types G₀ J F hJF hJ₀
      u v z (hsub z hz) hfull (hpack z hz) p heven)
  exact ⟨z, hz, hpack z hz, by simpa only [residualCharge, sum_modFourEdgeWeight] using hzero⟩

#print axioms ordinaryArithmetic_after_repair
#print axioms residualCharge_even_of_reference_character
#print axioms physical_repair_with_zero_character

end DLP.PaperC.SlackTransfer
