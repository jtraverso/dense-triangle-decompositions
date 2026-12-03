module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace DLP.PaperC

variable {V A : Type*} [AddCommGroup A]

/-- The lifted triples project to a base triangle and have a fixed label sum. -/
def labelSumLift (B : V → V → V → Prop) (q : A) (u v w : V × A) : Prop :=
  B u.1 v.1 w.1 ∧ u.2 + v.2 + w.2 = q

theorem labelSumLift_swap (B : V → V → V → Prop)
    (h : ∀ u v w, B u v w → B v u w) (q : A) {u v w : V × A}
    (ht : labelSumLift B q u v w) :
    labelSumLift B q v u w := by
  exact ⟨h _ _ _ ht.1, by simpa [add_comm v.2 u.2] using ht.2⟩

theorem labelSumLift_rotate (B : V → V → V → Prop)
    (h : ∀ u v w, B u v w → B v w u) (q : A) {u v w : V × A}
    (ht : labelSumLift B q u v w) :
    labelSumLift B q v w u := by
  exact ⟨h _ _ _ ht.1, by simpa [add_assoc, add_left_comm, add_comm] using ht.2⟩

theorem labelSumLift_projects_to_edges (R : V → V → Prop) (B : V → V → V → Prop)
    (h : ∀ u v w, B u v w → R u v ∧ R u w ∧ R v w)
    (q : A) {u v w : V × A} (ht : labelSumLift B q u v w) :
    R u.1 v.1 ∧ R u.1 w.1 ∧ R v.1 w.1 :=
  h _ _ _ ht.1

/-- Every lifted graph edge has exactly one completion if its projection does. -/
theorem labelSumLift_unique_completion (B : V → V → V → Prop) (q : A)
    (u v : V × A) (h : ∃! w, B u.1 v.1 w) :
    ∃! w, labelSumLift B q u v w := by
  obtain ⟨w, hw, hfinal⟩ := h
  let a := q - (u.2 + v.2)
  refine ⟨(w, a), ⟨hw, ?_⟩, ?_⟩
  · change u.2 + v.2 + (q - (u.2 + v.2)) = q
    rw [add_comm, sub_add_cancel]
  · intro candidate hc
    apply Prod.ext (hfinal _ hc.1)
    change candidate.2 = q - (u.2 + v.2)
    rw [← hc.2, add_comm, add_sub_cancel_right]

/-- Distinct label sums yield face-disjoint decompositions. -/
theorem labelSumLift_disjoint (B : V → V → V → Prop) {p q : A}
    (hne : p ≠ q) {u v w : V × A} (hp : labelSumLift B p u v w) :
    ¬ labelSumLift B q u v w :=
  fun hq => hne (hp.2.symm.trans hq.2)

abbrev LeeColor := ZMod 2 × ZMod 2

/-- The four Lee color labels are the elements of the Klein group.
The forbidden multisets are the all-zero triple, a triple with a zero and
two equal nonzero labels, and a triple of distinct nonzero labels. -/
theorem lee_color_sum_zero_iff (a b c : LeeColor) :
    a + b + c = 0 ↔
      (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b) ∨
      (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  revert a b c
  decide

/-- Keeping one color bit on the base and forcing the sum of the other
bit to be one guarantees a permitted Lee color triple. -/
theorem lee_permitted_of_second_bit (i j k a b c : ZMod 2)
    (h : a + b + c = 1) :
    ((i, a) : LeeColor) + (j, b) + (k, c) ≠ 0 := by
  intro hz
  have hzero : a + b + c = 0 := congrArg Prod.snd hz
  rw [h] at hzero
  exact one_ne_zero hzero

#print axioms labelSumLift_unique_completion
#print axioms labelSumLift_disjoint
#print axioms lee_color_sum_zero_iff
#print axioms lee_permitted_of_second_bit

end DLP.PaperC
