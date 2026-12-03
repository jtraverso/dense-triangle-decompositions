import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {R L : Type*} [Fintype R]

/-- Permutations of one column satisfying the labels requested so far. -/
def reserveColumnPatterns (label : R → L) (rows : Finset R) (request : R → L) :
    Finset (Equiv.Perm R) :=
  univ.filter (fun σ => ∀ r ∈ rows, label (σ r) = request r)

theorem reserve_column_permuted_count (label : R → L) (σ : Equiv.Perm R) (l : L) :
    (univ.filter (fun r => label (σ r) = l)).card = (univ.filter (fun r => label r = l)).card := by
  refine card_bij (fun r _ => σ r) ?_ ?_ ?_
  · intro r hr
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2⟩
  · intro r hr s hs h
    exact σ.injective h
  · intro r hr
    exact ⟨σ.symm r,mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hr).2⟩,
      σ.apply_symm_apply r⟩

/-- Swap the new queried row with a row bearing its requested label.
The switch is an involution and leaves all previous queried rows fixed. -/
theorem reserve_column_pattern_step (label request : R → L) (S : Finset R) (x : R)
    (hx : x ∉ S) :
    let A := reserveColumnPatterns label S request
    let B := reserveColumnPatterns label (insert x S) request
    ∑ σ ∈ A, ((univ \ S).filter (fun r => label (σ r) = request x)).card =
      B.card * (Fintype.card R - S.card) := by
  let A := reserveColumnPatterns label S request
  let B := reserveColumnPatterns label (insert x S) request
  let U : Finset R := univ \ S
  let W (σ : Equiv.Perm R) := U.filter (fun r => label (σ r) = request x)
  let sw (r : R) (σ : Equiv.Perm R) := (Equiv.swap x r).trans σ
  have hStep (r : R) (hr : r ∈ U) (σ : Equiv.Perm R) (a : R) (ha : a ∈ S) :
      sw r σ a = σ a := by
    have haX : a ≠ x := fun he => hx (he ▸ ha)
    have haR : a ≠ r := fun he => (mem_sdiff.mp hr).2 (he ▸ ha)
    simp [sw,Equiv.swap_apply_of_ne_of_ne haX haR]
  have hUndo (r : R) (σ : Equiv.Perm R) : sw r (sw r σ) = σ := by
    ext a
    simp [sw]
  have hMap (σ : Equiv.Perm R) (hσ : σ ∈ A) (r : R) (hr : r ∈ W σ) : sw r σ ∈ B := by
    obtain ⟨hU,hReq⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · simpa [sw] using hReq
    · rw [hStep r hU σ a ha]
      exact (mem_filter.mp hσ).2 a ha
  have hBack (σ : Equiv.Perm R) (hσ : σ ∈ B) (r : R) (hr : r ∈ U) :
      sw r σ ∈ A ∧ r ∈ W (sw r σ) := by
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨hr,?_⟩⟩
    · intro a ha
      rw [hStep r hr σ a ha]
      exact (mem_filter.mp hσ).2 a (mem_insert_of_mem ha)
    · simpa [sw] using (mem_filter.mp hσ).2 x (mem_insert_self x S)
  have hCard : (A.sigma W).card = (B.sigma (fun _ => U)).card := by
    refine card_bij (fun i _ => ⟨sw i.2 i.1,i.2⟩) ?_ ?_ ?_
    · rintro ⟨σ,r⟩ hi
      obtain ⟨hσ,hr⟩ := mem_sigma.mp hi
      exact mem_sigma.mpr ⟨hMap σ hσ r hr,(mem_filter.mp hr).1⟩
    · rintro ⟨σ,r⟩ _ ⟨τ,s⟩ _ he
      have hr : r = s := congrArg (fun i : Sigma (fun _ : Equiv.Perm R => R) => i.2) he
      subst s
      have h := congrArg (sw r ∘ Sigma.fst) he
      simp only [Function.comp_apply,hUndo] at h
      subst τ
      rfl
    · rintro ⟨σ,r⟩ hi
      obtain ⟨hσ,hr⟩ := mem_sigma.mp hi
      exact ⟨⟨sw r σ,r⟩,mem_sigma.mpr (hBack σ hσ r hr),by simp [hUndo]⟩
  rw [card_sigma,card_sigma,sum_const,Nat.nsmul_eq_mul] at hCard
  have hU : U.card = Fintype.card R - S.card := by
    rw [show U = univ \ S from rfl,card_sdiff_of_subset (subset_univ S),card_univ]
  rwa [hU] at hCard

/-- At most one candidate is lost per already specified row. This
inequality can be iterated even when the requested labels repeat. -/
theorem reserve_column_pattern_step_lower (label request : R → L) (S : Finset R) (x : R)
    (hx : x ∉ S) :
    (reserveColumnPatterns label S request).card *
        ((univ.filter (fun r => label r = request x)).card - S.card) ≤
      (reserveColumnPatterns label (insert x S) request).card * (Fintype.card R-S.card) := by
  rw [← reserve_column_pattern_step label request S x hx]
  rw [← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro σ _
  rw [← reserve_column_permuted_count label σ (request x)]
  have he : (univ \ S).filter (fun r => label (σ r) = request x) =
      (univ.filter (fun r => label (σ r) = request x)) \ S := by
    ext r
    simp only [mem_filter,mem_sdiff,mem_univ,true_and]
    exact and_comm
  rw [he]
  exact le_card_sdiff _ _

#print axioms reserve_column_pattern_step
#print axioms reserve_column_pattern_step_lower

end

end DLP.PaperC
