import ThreeBlockScaleNaming

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V C : Type*} [Fintype V] [Fintype C]

/-- A named vertex becomes a cell of its own. Other vertices keep
their original cell. -/
def scaleRefinedCell (cell : V → C) (named : Finset V) (u : V) : C ⊕ ↥named :=
  if hu : u ∈ named then Sum.inr ⟨u,hu⟩ else Sum.inl (cell u)

def scaleNamedLabels (named : Finset V) : Finset (C ⊕ ↥named) :=
  univ.image Sum.inr

omit [Fintype V] [Fintype C] in
theorem scale_named_labels_card (named : Finset V) :
    (scaleNamedLabels (C := C) named).card = named.card := by
  rw [scaleNamedLabels,card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_coe]

theorem scale_refined_named_singleton (cell : V → C) (named : Finset V)
    (x : C ⊕ ↥named) (hx : x ∈ scaleNamedLabels named) :
    ∃ u, scaleRefinedCell cell named u = x ∧
      ∀ w, scaleRefinedCell cell named w = x → w = u := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  refine ⟨u.1,by simp only [scaleRefinedCell,dite_eq_left u.2],?_⟩
  intro w
  by_cases hw : w ∈ named
  · simp only [scaleRefinedCell,dite_eq_left hw,Sum.inr.injEq]
    exact congrArg Subtype.val
  · simp [scaleRefinedCell,hw]

omit [Fintype V] [Fintype C] in
theorem scale_refined_cell_collapse (cell : V → C) (named : Finset V) (u : V) :
    (scaleRefinedCell cell named u).elim id (fun w => cell w.1) = cell u := by
  unfold scaleRefinedCell
  split <;> rfl

/-- The old cell label recovers both the old adjacency relation and
any old type predicate after refinement. -/
theorem scale_refined_template (cell : V → C) (named : Finset V)
    (adj : C → C → Prop) (allow : C → C → C → Prop) (u v w : V) :
    let collapse : C ⊕ ↥named → C := fun x => x.elim id (fun z => cell z.1)
    (adj (collapse (scaleRefinedCell cell named u)) (collapse (scaleRefinedCell cell named v)) ↔
      adj (cell u) (cell v)) ∧
    (allow (collapse (scaleRefinedCell cell named u)) (collapse (scaleRefinedCell cell named v))
      (collapse (scaleRefinedCell cell named w)) ↔ allow (cell u) (cell v) (cell w)) := by
  dsimp only
  simp only [scale_refined_cell_collapse,iff_self,and_self]

/-- The absolute naming gap applies to actual cell fibers. It names
whole small cells, and every surviving old label still has its full
fiber. At least one surviving fiber has order at least the total
vertex count divided by the original cell budget. -/
theorem scale_refine_small_cells (cell : V → C) (K : ℕ) (hK : Fintype.card C ≤ K)
    (a : ℕ → ℕ) (hMono : StrictMono a) (hSize : K*a (K+1) < Fintype.card V) :
    ∃ i ≤ K, ∃ named : Finset V,
      (∀ u, u ∈ named ↔ (univ.filter (fun v : V => cell v = cell u)).card < a i) ∧
      named.card ≤ K*a i ∧
      (∀ x : C,
        let kept := univ.filter (fun u : V => scaleRefinedCell cell named u = Sum.inl x)
        kept = ∅ ∨ a (i+1) ≤ kept.card) ∧
      ∃ top : C, Fintype.card V ≤ K*(univ.filter
        (fun u : V => scaleRefinedCell cell named u = Sum.inl top)).card ∧
        a (i+1) ≤ (univ.filter (fun u : V => scaleRefinedCell cell named u = Sum.inl top)).card := by
  let size (x : C) := (univ.filter (fun u : V => cell u = x)).card
  have hSum : Fintype.card V = ∑ x, size x := by
    simpa only [size,card_univ] using
      (card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset C))
        (f := cell) (fun _ _ => mem_univ _))
  obtain ⟨i,hi,hGap,hBudget,top,hTop,_,hTopSum⟩ :=
    scale_choose_named_cells size K hK a hMono (hSum ▸ hSize)
  let names := (univ : Finset C).filter (fun x => size x < a i)
  let named := (univ : Finset V).filter (fun u => cell u ∈ names)
  have hMem (u : V) : u ∈ named ↔ size (cell u) < a i := by simp [named,names]
  have hNamed : named.card ≤ K*a i := by
    rw [show named.card = ∑ x ∈ names, size x from
      (sum_card_fiberwise_eq_card_filter (univ : Finset V) names cell).symm]
    exact hBudget
  have hInl (u : V) (x : C) : scaleRefinedCell cell named u = Sum.inl x ↔ u ∉ named ∧ cell u = x := by
    by_cases hu : u ∈ named <;> simp [scaleRefinedCell,hu]
  have hKeep (x : C) (hx : a (i+1) ≤ size x) :
      (univ.filter (fun u : V => scaleRefinedCell cell named u = Sum.inl x)) =
        univ.filter (fun u : V => cell u = x) := by
    ext u
    simp only [mem_filter,mem_univ,true_and,hInl]
    refine ⟨And.right,fun hu => ⟨fun hn => ?_,hu⟩⟩
    exact (not_lt_of_ge ((hMono.monotone (Nat.le_succ i)).trans hx)) (hu ▸ (hMem u).mp hn)
  refine ⟨i,hi,named,hMem,hNamed,?_,top,?_⟩
  · intro x
    rcases hGap x with hSmall | hLarge
    · left
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hn,he⟩ := (hInl u x).mp (mem_filter.mp hu).2
      exact hn ((hMem u).mpr (he.symm ▸ hSmall))
    · right
      rw [hKeep x hLarge]
      exact hLarge
  · rw [hKeep top hTop]
    exact ⟨hSum.trans_le hTopSum,hTop⟩

#print axioms scale_named_labels_card
#print axioms scale_refined_named_singleton
#print axioms scale_refined_template
#print axioms scale_refine_small_cells

end

end DLP.PaperC
