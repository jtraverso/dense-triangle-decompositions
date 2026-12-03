import ThreeBlockPlacementRectangularWords

namespace DLP.PaperC

open Finset MeasureTheory
open scoped Classical

set_option maxHeartbeats 1000000

noncomputable section

variable {R L : Type*} {A : Finset R} [MeasurableSpace (Equiv.Perm (↥A))]

theorem reserve_physical_column_marginal (word : (↥A) → L) (r : R) (l : L)
    (hMeas : MeasurableSet {σ : Equiv.Perm (↥A) | reserveColumnShuffle word σ r = some l}) :
    (PMF.uniformOfFintype (Equiv.Perm (↥A))).toMeasure.real
        {σ : Equiv.Perm (↥A) | reserveColumnShuffle word σ r = some l} =
      if r ∈ A then (univ.filter (fun s => word s = l)).card / (A.card : ℝ) else 0 := by
  by_cases hr : r ∈ A
  · let root : (↥A) := ⟨r,hr⟩
    have he : {σ : Equiv.Perm (↥A) | reserveColumnShuffle word σ r = some l} =
        {σ : Equiv.Perm (↥A) | ∀ a ∈ ({root} : Finset (↥A)), word (σ a) = (fun _ => l) a} := by
      ext σ
      simp [reserveColumnShuffle,hr,root]
    have hp : MeasurableSet {σ : Equiv.Perm (↥A) | ∀ a ∈ ({root} : Finset (↥A)),
        word (σ a) = (fun _ : ↥A => l) a} := he ▸ hMeas
    have h := reserve_shuffled_column_marginal (R := ↥A) word (fun _ => l) root hp
    rw [ite_eq_left hr]
    calc
      _ = (PMF.uniformOfFintype (Equiv.Perm (↥A))).toMeasure.real
            {σ : Equiv.Perm (↥A) | ∀ a ∈ ({root} : Finset (↥A)),
              word (σ a) = (fun _ : ↥A => l) a} :=
        congrArg (PMF.uniformOfFintype (Equiv.Perm (↥A))).toMeasure.real he
      _ = (univ.filter (fun s => word s = l)).card / (Fintype.card (↥A) : ℝ) := by
        convert h using 7
      _ = _ := congrArg (fun t : ℕ => (univ.filter (fun s => word s = l)).card / (t : ℝ))
        (Fintype.card_coe A)
  · have he : {σ : Equiv.Perm (↥A) | reserveColumnShuffle word σ r = some l} = ∅ := by
      ext σ
      simp [reserveColumnShuffle,hr]
    simp [he,hr]

/-- Convert a pattern on physical rows into a pattern in the
permutation space for this column. -/
theorem reserve_physical_column_pattern_lower (word : (↥A) → L) (S : Finset R) (kind : R → L)
    (hS : S ⊆ A) (hA : 0 < A.card) (k lower : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hSize : S.card ≤ k)
    (hCount : ∀ r ∈ S, lower ≤ (univ.filter (fun s => word s = kind r)).card)
    (hSlack : γ*(A.card : ℝ) ≤ ((lower-k : ℕ) : ℝ))
    (hMeas : MeasurableSet {σ : Equiv.Perm (↥A) |
      ∀ r ∈ S, reserveColumnShuffle word σ r = some (kind r)}) :
    γ^S.card ≤ (PMF.uniformOfFintype (Equiv.Perm (↥A))).toMeasure.real
      {σ : Equiv.Perm (↥A) | ∀ r ∈ S, reserveColumnShuffle word σ r = some (kind r)} := by
  let f (s : ↥S) : ↥A := ⟨s.1,hS s.2⟩
  let T := S.attach.image f
  have hf : Function.Injective f := by
    intro s t h
    exact Subtype.ext (congrArg (fun a : ↥A => (a : R)) h)
  have hCard : T.card = S.card := by
    rw [show T = S.attach.image f from rfl,card_image_of_injective _ hf,card_attach]
  have he : {σ : Equiv.Perm (↥A) | ∀ r ∈ S, reserveColumnShuffle word σ r = some (kind r)} =
      {σ : Equiv.Perm (↥A) | ∀ r ∈ T, word (σ r) = (kind ∘ Subtype.val) r} := by
    ext σ
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h r hr
      obtain ⟨s,_,rfl⟩ := mem_image.mp hr
      simpa [reserveColumnShuffle,f,hS s.2] using h s.1 s.2
    · intro h r hr
      have hmem : f ⟨r,hr⟩ ∈ T := mem_image_of_mem _ (mem_attach _ _)
      simpa [reserveColumnShuffle,f,hS hr] using h _ hmem
  have hCount' (r : ↥A) (hr : r ∈ T) :
      lower ≤ (univ.filter (fun s => word s = (kind ∘ Subtype.val) r)).card := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hr
    exact hCount s.1 s.2
  have hSize' : T.card ≤ k := hCard.trans_le hSize
  have hA' : 0 < Fintype.card (↥A) := by rw [Fintype.card_coe]; exact hA
  have hSlack' : γ*(Fintype.card (↥A) : ℝ) ≤ ((lower-k : ℕ) : ℝ) := by
    rw [Fintype.card_coe]
    exact hSlack
  have hMeas' : MeasurableSet {σ : Equiv.Perm (↥A) | ∀ r ∈ T,
      word (σ r) = (kind ∘ Subtype.val) r} := he ▸ hMeas
  have h := reserve_shuffled_column_probability_lower (R := ↥A) word (kind ∘ Subtype.val)
    T k lower hγ hA' hSize' hCount' hSlack' hMeas'
  calc
    _ = γ^T.card := congrArg (fun t : ℕ => γ^t) hCard.symm
    _ ≤ _ := by
      convert h using 7
    _ = _ := congrArg (PMF.uniformOfFintype (Equiv.Perm (↥A))).toMeasure.real he.symm

#print axioms reserve_physical_column_marginal
#print axioms reserve_physical_column_pattern_lower

end

end DLP.PaperC
