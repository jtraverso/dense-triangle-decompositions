module

public import R08ActiveDrift
public import R08AdaptiveExposure

@[expose] public section

namespace DLP.Round8
open Finset Pseudorandom

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E]

structure FrozenGreedyState (E : Type*) where
  free : Finset E
  live : Finset (Finset E)
  relative : E → ℝ
  running : Bool

/-- The guard looks at the current free rows. Previously killed rows
retain their last values without entering the stopping test. -/
def frozenGreedyOpen (w : Finset E → ℝ) (γ : ℝ) (x : FrozenGreedyState E) : Prop :=
  x.running = true ∧ 0 < (∑ T ∈ x.live, w T) ∧ ∀ e ∈ x.free, |x.relative e| ≤ γ

def frozenGreedyIndex (w : Finset E → ℝ) (γ : ℝ) (x : FrozenGreedyState E) :
    Finset (Finset E) × Bool :=
  (x.live,decide (frozenGreedyOpen w γ x))

/-- Available triangles have probability proportional to weight.
The inactive row chooses none and has unit total mass. -/
def frozenGreedyKernel (w : Finset E → ℝ) (s : Finset (Finset E) × Bool) :
    Option (Finset E) → ℝ
  | none => if s.2 = true ∧ 0 < (∑ C ∈ s.1, w C) then 0 else 1
  | some T => if s.2 = true ∧ 0 < (∑ C ∈ s.1, w C) ∧ T ∈ s.1
      then w T/(∑ C ∈ s.1, w C) else 0

theorem frozenGreedyKernel_isPMF (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T) :
    IsPMF (frozenGreedyKernel w) := by
  constructor
  · intro s c
    cases c with
    | none =>
        simp only [frozenGreedyKernel]
        split_ifs <;> norm_num
    | some T =>
        simp only [frozenGreedyKernel]
        split_ifs with h
        · exact div_nonneg (hw T) h.2.1.le
        · exact le_refl _
  · intro s
    rw [Fintype.sum_option]
    by_cases hs : s.2 = true ∧ 0 < (∑ C ∈ s.1, w C)
    · obtain ⟨hb,hz⟩ := hs
      simp only [frozenGreedyKernel,hb,hz,true_and,ite_true,zero_add]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
      rw [show (∑ C ∈ s.1, w C/(∑ T ∈ s.1, w T)) = 1 by
        rw [← div_self hz.ne']
        simp only [div_eq_mul_inv,sum_mul]]
    · have hzero (T : Finset E) : ¬(s.2 = true ∧ 0 < (∑ C ∈ s.1, w C) ∧ T ∈ s.1) :=
        fun h => hs ⟨h.1,h.2.1⟩
      simp [frozenGreedyKernel,hs,hzero]

/-- Permit the step crossing the guard, then freeze on the next step.
For the chosen triple its three rows freeze immediately. -/
def frozenGreedyStep (w : Finset E → ℝ) (γ kNext : ℝ) (x : FrozenGreedyState E)
    (choice : Option (Finset E)) : FrozenGreedyState E :=
  if frozenGreedyOpen w γ x then
    match choice with
    | none => { x with running := false }
    | some C =>
      if C ∈ x.live then
        let H := x.live.filter (fun T => Disjoint T C)
        ⟨x.free \ C,H,(fun e => if e ∈ x.free \ C
          then availableLoad H w e/kNext-1 else x.relative e),true⟩
      else { x with running := false }
  else { x with running := false }

omit [Fintype E] in
theorem frozenGreedyKernel_active (w : Finset E → ℝ) {γ : ℝ}
    {x : FrozenGreedyState E} (hx : frozenGreedyOpen w γ x) (T : Finset E) :
    frozenGreedyKernel w (frozenGreedyIndex w γ x) (some T) =
      if T ∈ x.live then w T/(∑ C ∈ x.live, w C) else 0 := by
  simp [frozenGreedyKernel,frozenGreedyIndex,hx,hx.2.1]

/-- A legal active choice deletes three resources and keeps exactly
the faces disjoint from that choice. -/
theorem frozenGreedyStep_active (w : Finset E → ℝ) {γ kNext : ℝ}
    {x : FrozenGreedyState E} (hx : frozenGreedyOpen w γ x)
    {C : Finset E} (hC : C ∈ x.live) (hfree : C ⊆ x.free) (hC₃ : C.card = 3) :
    let y := frozenGreedyStep w γ kNext x (some C)
    y.free.card+3 = x.free.card ∧
    y.live = x.live.filter (fun T => Disjoint T C) ∧
    ∀ e ∈ C, y.relative e = x.relative e := by
  dsimp only
  simp only [frozenGreedyStep,ite_eq_left hx,ite_eq_left hC]
  refine ⟨?_,trivial,?_⟩
  · simpa only [hC₃] using card_sdiff_add_card_eq_card hfree
  · intro e he
    simp [he]

/-- The live family is still the restriction of the original family
to the free resources, including after the process has stopped. -/
theorem frozenGreedyStep_preserves_live (w : Finset E → ℝ) (γ kNext : ℝ)
    (H : Finset (Finset E)) (x : FrozenGreedyState E)
    (hx : x.live = H.filter (fun T => T ⊆ x.free)) (choice : Option (Finset E)) :
    let y := frozenGreedyStep w γ kNext x choice
    y.live = H.filter (fun T => T ⊆ y.free) := by
  dsimp only
  by_cases hopen : frozenGreedyOpen w γ x
  · cases choice with
    | none => simpa [frozenGreedyStep,hopen] using hx
    | some C =>
      by_cases hC : C ∈ x.live
      · simp only [frozenGreedyStep,ite_eq_left hopen,ite_eq_left hC]
        rw [hx]
        ext T
        simp only [mem_filter]
        have hiff : T ⊆ x.free \ C ↔ T ⊆ x.free ∧ Disjoint T C := by
          constructor
          · intro h
            exact ⟨fun v hv => (mem_sdiff.mp (h hv)).1,
              Finset.disjoint_left.mpr (fun _ hv => (mem_sdiff.mp (h hv)).2)⟩
          · rintro ⟨h,hdisj⟩ v hv
            exact mem_sdiff.mpr ⟨h hv,Finset.disjoint_left.mp hdisj hv⟩
        tauto
      · simpa [frozenGreedyStep,hopen,hC] using hx
  · simpa [frozenGreedyStep,hopen] using hx

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedyKernel_isPMF
#print axioms DLP.Round8.frozenGreedyKernel_active
#print axioms DLP.Round8.frozenGreedyStep_active
#print axioms DLP.Round8.frozenGreedyStep_preserves_live
