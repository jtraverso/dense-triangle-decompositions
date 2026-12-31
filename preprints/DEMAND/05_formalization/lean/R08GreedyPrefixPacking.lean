module

public import R08DegreeTracking

@[expose] public section

namespace DLP.Round8
open Finset

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

def frozenGreedyChoice (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ)
    (γ : ℝ) (k : ℕ → ℝ) (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (i : Fin n) : Option (Finset E) :=
  ω i (frozenGreedyIndex w γ (frozenGreedyRun F H w γ k i ω))

/-- The unordered list of actual selected triangles, recorded in the
same table space as the concentration argument. -/
def frozenGreedyPrefix (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ)
    (γ : ℝ) (k : ℕ → ℝ) (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E)) :
    ℕ → Finset (Finset E)
  | 0 => ∅
  | i+1 =>
    let P := frozenGreedyPrefix F H w γ k ω i
    if hi : i < n then
      match frozenGreedyChoice F H w γ k ω ⟨i,hi⟩ with
      | none => P
      | some T => insert T P
    else P

theorem runningGreedy_choice (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ)
    (γ : ℝ) (k : ℕ → ℝ) (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (i : Fin n) :
    let x := frozenGreedyRun F H w γ k i ω
    let y := frozenGreedyRun F H w γ k (i+1) ω
    y.running = true → ∃ T ∈ H, frozenGreedyChoice F H w γ k ω i = some T ∧
      T ⊆ x.free ∧ y.free = x.free \ T := by
  intro x y hy
  let a := frozenGreedyChoice F H w γ k ω i
  have hstep : y = frozenGreedyStep w γ (k (i+1)) x a := by
    simp only [y,frozenGreedyRun,adaptiveState,dite_eq_left i.isLt,a,frozenGreedyChoice,x]
  rw [hstep] at hy
  by_cases hx : frozenGreedyOpen w γ x
  · cases ha : a with
    | none => simp [ha,frozenGreedyStep,hx] at hy
    | some T =>
      by_cases hT : T ∈ x.live
      · have hl : x.live = H.filter (fun U => U ⊆ x.free) := frozenGreedyRun_live F H w γ k ω i
        have ⟨hTH,hsub⟩ := mem_filter.mp (hl ▸ hT)
        refine ⟨T,hTH,ha,hsub,?_⟩
        rw [hstep,ha]
        simp [frozenGreedyStep,hx,hT]
      · simp [ha,frozenGreedyStep,hx,hT] at hy
  · simp [frozenGreedyStep,hx] at hy

set_option maxHeartbeats 1100000 in
/-- An active prefix is a literal packing of the observed choices.
Its edge union is exactly the complement of the free set. -/
theorem runningGreedy_prefix_packing (F : Finset E) (H : Finset (Finset E))
    (w : Finset E → ℝ) (hthree : ∀ T ∈ H, T.card = 3)
    (γ : ℝ) (k : ℕ → ℝ) (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (j : ℕ) (hj : j ≤ n) :
    let Y := frozenGreedyRun F H w γ k
    let D := frozenGreedyPrefix F H w γ k ω
    (Y j ω).running = true →
      (D j).card = j ∧ D j ⊆ H ∧ ((D j : Set (Finset E)).PairwiseDisjoint id) ∧
      (D j).biUnion id = F \ (Y j ω).free := by
  intro Y D hrun
  induction j with
  | zero =>
    simp [D,Y,frozenGreedyPrefix,frozenGreedyRun,adaptiveState,initialGreedyState]
  | succ j ih =>
    have hj' : j < n := by omega
    have hr := running_prefix_of_terminal F H w γ k ω hj hrun j (by omega)
    obtain ⟨hDcard,hDH,hDdis,hDe⟩ := ih hj'.le hr
    obtain ⟨T,hTH,hchoice,hsub,hfree⟩ :=
      runningGreedy_choice F H w γ k ω ⟨j,hj'⟩ hrun
    have hnext : D (j+1) = insert T (D j) := by
      simp only [D,frozenGreedyPrefix,dite_eq_left hj',hchoice]
    have hsep : Disjoint T ((D j).biUnion id) := by
      rw [hDe]
      exact Finset.disjoint_left.mpr (fun _ he hf => (mem_sdiff.mp hf).2 (hsub he))
    have hnew : T ∉ D j := by
      intro ht
      obtain ⟨e,he⟩ := card_pos.mp (by rw [hthree T hTH]; decide)
      exact Finset.disjoint_left.mp hsep he (mem_biUnion.mpr ⟨T,ht,he⟩)
    rw [hnext]
    refine ⟨by rw [card_insert_of_notMem hnew,hDcard],insert_subset_iff.mpr ⟨hTH,hDH⟩,?_,?_⟩
    · rw [coe_insert,Set.pairwiseDisjoint_insert]
      refine ⟨hDdis,fun U hU _ => ?_⟩
      exact hsep.mono_right (fun e he => mem_biUnion.mpr ⟨U,hU,he⟩)
    · rw [biUnion_insert,id_eq,hDe]
      change T ∪ (F \ (Y j ω).free) = F \ (Y (j+1) ω).free
      rw [show (Y (j+1) ω).free = (Y j ω).free \ T from hfree]
      have hTF : T ⊆ F := hsub.trans (frozenGreedyRun_free_subset F H w γ k ω j)
      ext e
      simp only [mem_union,mem_sdiff]
      constructor
      · rintro (he | ⟨he,hn⟩)
        · exact ⟨hTF he,fun h => h.2 he⟩
        · exact ⟨he,fun h => hn h.1⟩
      · rintro ⟨he,hn⟩
        by_cases hh : e ∈ T
        · exact Or.inl hh
        · exact Or.inr ⟨he,fun hf => hn ⟨hf,hh⟩⟩

end
end DLP.Round8

#print axioms DLP.Round8.runningGreedy_choice
#print axioms DLP.Round8.runningGreedy_prefix_packing
