module

public import R08GreedyPrefixPacking

@[expose] public section

namespace DLP.Round8
open Finset

noncomputable section
open Classical

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

omit [Fintype E] in
/-- The unordered prefix is precisely the image of the ordered choices. -/
theorem frozenGreedy_prefix_image (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ)
    (γ : ℝ) (k : ℕ → ℝ) (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (t : ℕ) (ht : t ≤ n) (T : Fin t → Finset E)
    (hT : ∀ i, frozenGreedyChoice F H w γ k ω (Fin.castLE ht i) = some (T i)) :
    frozenGreedyPrefix F H w γ k ω t = univ.image T := by
  induction t with
  | zero => simp [frozenGreedyPrefix]
  | succ t ih =>
    have ht' : t ≤ n := by omega
    have hi : t < n := by omega
    have hprev := ih ht' (fun i => T i.castSucc) (fun i => hT i.castSucc)
    have hlast := hT (Fin.last t)
    have hchoice : frozenGreedyChoice F H w γ k ω ⟨t,hi⟩ = some (T (Fin.last t)) := hlast
    rw [frozenGreedyPrefix,dite_eq_left hi,hchoice,hprev]
    ext U
    simp only [mem_insert,mem_image,mem_univ,true_and]
    constructor
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨Fin.last t,rfl⟩
      · exact ⟨i.castSucc,rfl⟩
    · rintro ⟨i,rfl⟩
      refine Fin.lastCases (motive := fun i => T i = T (Fin.last t) ∨
        ∃ b : Fin t, T b.castSucc = T i) (Or.inl rfl) (fun b => Or.inr ⟨b,rfl⟩) i

/-- A running prefix orders its packing bijectively, so there are
exactly `t!` possible orders of that underlying packing. -/
theorem runningGreedy_prefix_order (F : Finset E) (H : Finset (Finset E)) (w : Finset E → ℝ)
    (hthree : ∀ T ∈ H, T.card = 3) (γ : ℝ) (k : ℕ → ℝ)
    (ω : Fin n → (Finset (Finset E) × Bool) → Option (Finset E))
    (t : ℕ) (ht : t ≤ n) (hrun : (frozenGreedyRun F H w γ k t ω).running = true)
    (T : Fin t → Finset E) (hT : ∀ i, frozenGreedyChoice F H w γ k ω (Fin.castLE ht i) = some (T i)) :
    let D := frozenGreedyPrefix F H w γ k ω t
    (∃ e : Fin t ≃ ↥D, ∀ i, (e i).val = T i) ∧ Fintype.card (Fin t ≃ ↥D) = t.factorial := by
  intro D
  have hd : D = univ.image T := frozenGreedy_prefix_image F H w γ k ω t ht T hT
  have hcard := (runningGreedy_prefix_packing F H w hthree γ k ω t ht hrun).1
  let f (i : Fin t) : ↥D := ⟨T i,hd.symm ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hsurj : Function.Surjective f := by
    intro U
    have hU : U.val ∈ univ.image T := by rw [← hd]; exact U.property
    obtain ⟨i,_,hi⟩ := mem_image.mp hU
    exact ⟨i,Subtype.ext hi⟩
  have he : Fintype.card (Fin t) = Fintype.card (↥D) := by rw [Fintype.card_fin,Fintype.card_coe]; exact hcard.symm
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj,he⟩)
  exact ⟨⟨e,fun _ => rfl⟩,by rw [Fintype.card_equiv e,Fintype.card_fin]⟩

end
end DLP.Round8

#print axioms DLP.Round8.frozenGreedy_prefix_image
#print axioms DLP.Round8.runningGreedy_prefix_order
