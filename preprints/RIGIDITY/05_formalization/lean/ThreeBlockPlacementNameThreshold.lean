import ThreeBlockScaleRefinement

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Choose the host order threshold after fixing the order required
for every possible budget of singleton names. -/
theorem placement_choose_named_order (K : ℕ) (needed : ℕ → ℕ) :
    ∃ N : ℕ, ∀ {C V : Type} [Fintype C] [Fintype V], Fintype.card C ≤ K →
      N ≤ Fintype.card V → ∀ cell : V → C,
      ∃ H : ℕ, ∃ named : Finset V, named.card ≤ H ∧
        (∀ x : C, let kept := univ.filter (fun u : V => scaleRefinedCell cell named u = Sum.inl x)
          kept = ∅ ∨ max 2 (needed H) ≤ kept.card) ∧
        ∃ top : C, max 2 (needed H) ≤ (univ.filter
          (fun u : V => scaleRefinedCell cell named u = Sum.inl top)).card := by
  obtain ⟨a,_,hMono,hNeed⟩ := scale_choose_naming_thresholds K (fun H => max 2 (needed H))
  refine ⟨K*a (K+1)+1,?_⟩
  intro C V _ _ hK hN cell
  obtain ⟨i,_,named,_,hNamed,hKept,top,_,hTop⟩ := scale_refine_small_cells cell K hK a hMono hN
  have h := (hNeed i).le
  exact ⟨K*a i,named,hNamed,(fun x => (hKept x).imp_right (fun hx => h.trans hx)),top,h.trans hTop⟩

#print axioms placement_choose_named_order

end DLP.PaperC
