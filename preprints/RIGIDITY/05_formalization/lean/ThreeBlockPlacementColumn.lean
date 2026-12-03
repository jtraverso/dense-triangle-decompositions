import Mathlib.Data.Fintype.BigOperators

namespace DLP.PaperC

open Finset
open scoped Classical

/-- A column with the prescribed multiplicities. Three independent
applications with the same total give the starting table for a type. -/
theorem placement_column_of_degrees {A : Type*} [Fintype A]
    (d : A → ℕ) (p : ℕ) (hTotal : ∑ a : A, d a = p) :
    ∃ entry : Fin p → A, ∀ a, (univ.filter (fun r => entry r = a)).card = d a := by
  have hc : Fintype.card (Sigma fun a => Fin (d a)) = p := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using hTotal
  let e : Fin p ≃ Sigma fun a => Fin (d a) := (Fintype.equivFinOfCardEq hc).symm
  let entry (r : Fin p) := (e r).1
  refine ⟨entry,?_⟩
  intro a
  have h : ((univ : Finset (Fin p)).filter (fun r => entry r = a)).card =
      (univ : Finset (Fin (d a))).card := by
    refine card_bij (fun r hr => cast (congrArg (fun a => Fin (d a)) (mem_filter.mp hr).2) (e r).2)
      ?_ ?_ ?_
    · intro r hr
      exact mem_univ _
    · intro r hr s hs hEq
      apply e.injective
      have hr' := (mem_filter.mp hr).2
      have hs' := (mem_filter.mp hs).2
      have hCast (v : Sigma fun a => Fin (d a)) (hv : v.1 = a) :
          (⟨a,cast (congrArg (fun a => Fin (d a)) hv) v.2⟩ :
            Sigma fun a => Fin (d a)) = v := by
        cases v with
        | mk i j =>
          change i = a at hv
          subst i
          rfl
      have hR := hCast (e r) hr'
      have hS := hCast (e s) hs'
      rw [← hR,← hS,hEq]
    · intro i _
      let r := e.symm ⟨a,i⟩
      have hr : e r = ⟨a,i⟩ := e.apply_symm_apply _
      have hmem : r ∈ (univ : Finset (Fin p)).filter (fun r => entry r = a) :=
        mem_filter.mpr ⟨mem_univ _,congrArg Sigma.fst hr⟩
      refine ⟨r,hmem,?_⟩
      have hCanon : ∀ (v : Sigma fun a => Fin (d a)) (h : v = ⟨a,i⟩),
          cast (congrArg (fun a => Fin (d a)) (congrArg Sigma.fst h)) v.2 = i := by
        rintro _ rfl
        rfl
      exact hCanon _ hr
  simpa only [card_univ,Fintype.card_fin] using h

#print axioms placement_column_of_degrees

end DLP.PaperC
