module

public import R14InstalledPhysicalReserve
public import R14SoftPhysicalReserve
public import R14UniformPlacementCaps
public import R11CatalogueConflicts

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round11

noncomputable section
open Classical

/-- Refined edge multiplicity controls both the size and the vertex
root load of the ordinary catalogue. -/
theorem refined_catalogue_root_budgets {V : Type} [Fintype V]
    (D : SimpleGraph V) [DecidableRel D.Adj] (d M : ℕ) (W : Finset (Finset V))
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hW : ∀ T ∈ W, T.card = 3 ∧ triEdges T ⊆ D.edgeFinset)
    (hM : ∀ e, (catalogueThrough W e).card ≤ M) :
    W.card ≤ M*Fintype.card V*d ∧
      ∀ w, (W.filter (fun T => w ∈ T)).card ≤ M*d := by
  have hEdges : D.edgeFinset.card ≤ Fintype.card V*d := by
    have hs : ∑ v : V, D.degree v ≤ ∑ _v : V, d := sum_le_sum (fun w _ => hD w)
    rw [sum_degrees_eq_twice_card_edges] at hs
    simp only [sum_const,card_univ,nsmul_eq_mul] at hs
    change 2*D.edgeFinset.card ≤ Fintype.card V*d at hs
    omega
  have hc := catalogue_size_from_refinement D.edgeFinset W M hW (fun e _ => hM e)
  have hp := Nat.mul_le_mul_right M hEdges
  constructor
  · calc
      _ ≤ 3*W.card := by omega
      _ ≤ D.edgeFinset.card*M := hc
      _ ≤ _ := hp.trans_eq (by ring)
  · intro w
    have hr := root_load_from_edge_multiplicity W id D.edgeFinset M hW (fun e _ => hM e) w
    rw [protected_incidence_count] at hr
    exact hr.trans ((Nat.mul_le_mul_right M (hD w)).trans_eq (Nat.mul_comm _ _))

/-- Use the uniform placement caps on an ordinary catalogue of fixed
multiplicity. The same bound covers the all-soft host. -/
theorem physical_reserve_from_refined_selector (M : ℕ) :
    ∃ L N : ℕ, 0 < L ∧
      ∀ {V : Type} [Fintype V] (C : Complex V) {d₁ d₂ : ℝ},
        N ≤ Fintype.card V → C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → 637*d₁+500*d₂ ≤ 137 →
        ∀ (D : SimpleGraph V) [DecidableRel D.Adj] (d : ℕ) (W : Finset (Finset V)) (X O : Finset (Sym2 V)),
          1 ≤ d → L*d ≤ Fintype.card V → (∀ w, (D.neighborFinset w).card ≤ d) →
          X ⊆ D.edgeFinset → O ⊆ D.edgeFinset → Disjoint O X →
          (∀ T ∈ W, T ∈ C.graph.cliqueFinset 3 ∧ triEdges T ⊆ D.edgeFinset) →
          (∀ e, (catalogueThrough W e).card ≤ M) →
          (∃ h ≤ (W.filter (fun T => T ∈ hardLayer C 4)).card,
            ∀ S ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) S →
              ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
                (TypedEncoding.types (ordinaryComplex C)) (O ∪ S) Q ∧
                  decompositionParity (hardMark C) Q = (h : ZMod 2)) →
          ∃ A : Finset (Sym2 V), Disjoint A X ∧ A ⊆ edges (TypedEncoding.host C) ∧
            (∀ w, ((X ∪ A).filter (fun e => w ∈ e)).card ≤ L*d) ∧
            ∀ S ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) S →
              ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ S) F := by
  obtain ⟨L,N,hL,hcap⟩ := catalogue_cap_parameters M 2000000000 (by decide)
  refine ⟨L,max N 100000,hL,?_⟩
  intro V _ C d₁ d₂ hn hd h₁ h₂ hreg D _ d W X O hd₀ hdL hD hXD hOD hOX hW hM hSel
  obtain ⟨h,hh,hSel⟩ := hSel
  let m := (W.filter (fun T => T ∈ hardLayer C 4)).card
  have hm : m ≤ W.card := card_le_card (filter_subset _ _)
  obtain ⟨hsize,hR⟩ := refined_catalogue_root_budgets D d M W hD
    (fun T hT => ⟨(mem_cliqueFinset_iff.mp (hW T hT).1).card_eq,(hW T hT).2⟩) hM
  obtain ⟨K,B,hK,hWcap,hBank,hsmall,hFresh,hPair,hFinal⟩ :=
    hcap (Fintype.card V) d W.card m h ((le_max_left _ _).trans hn) hd₀ hdL hsize hm
  have hOrder : (100000 : ℝ) ≤ C.order := by
    unfold Complex.order
    exact_mod_cast (le_max_right N 100000).trans hn
  have heq : 2*((Fintype.card V : ℝ)/((2000000000 : ℕ) : ℝ)) = C.order/10^9 := by
    unfold Complex.order
    push_cast
    ring
  rw [heq] at hsmall hPair
  have hWD : W.biUnion triEdges ⊆ D.edgeFinset := by
    intro e he
    obtain ⟨T,hT,he⟩ := mem_biUnion.mp he
    exact (hW T hT).2 he
  by_cases hHard : (hardLayer C 4).Nonempty
  · obtain ⟨A,hAX,hA,hDeg,hMode⟩ := installed_reserve_of_fixed_catalogue C hd h₁ h₂ hreg hOrder hHard W
      (fun T hT => (hW T hT).1) X O hOX h hh hSel D d (M*d) K B hK hD hXD hOD hWD hR hWcap hBank (by simpa only [Nat.cast_mul] using hsmall) hPair
    exact ⟨A,hAX,hA,fun w => (hDeg w).trans (by omega),hMode⟩
  · have hsoft (T : Finset V) (hT : T ∈ W) : T ∈ absorbableLayer C 4 := by
      by_contra hT'
      exact hHard ⟨T,mem_sdiff.mpr ⟨(hW T hT).1,hT'⟩⟩
    have hselect (S : Finset (Sym2 V)) (hS : S ⊆ X)
        (hSc : IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) S) :
        ∃ Q ⊆ W, IsDecomposition (TypedEncoding.host (ordinaryComplex C))
          (TypedEncoding.types (ordinaryComplex C)) (O ∪ S) Q := by
      obtain ⟨Q,hQ,hD,_⟩ := hSel S hS hSc
      exact ⟨Q,hQ,hD⟩
    obtain ⟨A,hAX,hA,hDeg,hMode⟩ := installed_reserve_of_soft_catalogue C (by linarith) W hsoft X O hOX
      hselect D d (M*d) K B hK hD hXD hOD hWD hR hWcap (by
        have h₀ : (0 : ℝ) ≤ M*d+K := by positivity
        push_cast
        linarith only [hsmall,h₀])
    exact ⟨A,hAX,hA,fun w => (hDeg w).trans (by omega),hMode⟩

end
end DLP.Round14

#print axioms DLP.Round14.refined_catalogue_root_budgets
#print axioms DLP.Round14.physical_reserve_from_refined_selector
