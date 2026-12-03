import ThreeBlockScaleGaps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace DLP.PaperC

open Finset
open scoped Classical

/-- Choose the absolute size thresholds before the host is known.
The next endpoint may depend on the entire order threshold required
after naming all vertices below the current endpoint. -/
theorem scale_choose_naming_thresholds (K : ℕ) (needed : ℕ → ℕ) :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ StrictMono a ∧ ∀ i, needed (K*a i) < a (i+1) := by
  let a : ℕ → ℕ := fun i => Nat.rec 1 (fun _ v => max (v+1) (needed (K*v)+1)) i
  refine ⟨a,rfl,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro i
    change a i < max (a i+1) (needed (K*a i)+1)
    exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  · intro i
    change needed (K*a i) < max (a i+1) (needed (K*a i)+1)
    exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)

/-- An empty interval of the preselected absolute size thresholds
bounds the number of named vertices and leaves every other cell
above the next endpoint. The largest cell is among the latter. -/
theorem scale_choose_named_cells {A : Type*} [Fintype A] (size : A → ℕ) (K : ℕ)
    (hK : Fintype.card A ≤ K) (a : ℕ → ℕ) (hMono : StrictMono a)
    (hOrder : K*a (K+1) < ∑ x, size x) :
    ∃ i ≤ K,
      (∀ x, size x < a i ∨ a (i+1) ≤ size x) ∧
      (∑ x ∈ univ.filter (fun x => size x < a i), size x) ≤ K*a i ∧
      ∃ top : A, a (i+1) ≤ size top ∧ (∀ x, size x ≤ size top) ∧
        (∑ x, size x) ≤ K*size top := by
  let values := (univ : Finset A).image size
  have hValues : values.card ≤ K :=
    (show values.card ≤ (univ : Finset A).card from card_image_le).trans (by simpa using hK)
  obtain ⟨i,hi,hEmpty⟩ := exists_empty_bin values (range (K+1))
    (fun i v => a i ≤ v ∧ v < a (i+1))
    (fun i _ j _ v _ hi hj => by
      rcases lt_trichotomy i j with hij | heq | hji
      · exact (not_lt_of_ge ((hMono.monotone (Nat.succ_le_of_lt hij)).trans hj.1) hi.2).elim
      · exact heq
      · exact (not_lt_of_ge ((hMono.monotone (Nat.succ_le_of_lt hji)).trans hi.1) hj.2).elim)
    (by rw [card_range]; exact Nat.lt_succ_of_le hValues)
  have hiK : i ≤ K := Nat.le_of_lt_succ (mem_range.mp hi)
  have hCases (x : A) : size x < a i ∨ a (i+1) ≤ size x := by
    by_cases hx : size x < a i
    · exact Or.inl hx
    · exact Or.inr (not_lt.mp (fun h =>
        hEmpty _ (mem_image_of_mem _ (mem_univ x)) ⟨not_lt.mp hx,h⟩))
  refine ⟨i,hiK,hCases,?_,?_⟩
  · let named := (univ : Finset A).filter (fun x => size x < a i)
    have hn : named.card ≤ K := (card_le_univ named).trans hK
    change (∑ x ∈ named, size x) ≤ K*a i
    calc
      _ ≤ ∑ _x ∈ named, a i := sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
      _ = named.card*a i := by simp [sum_const,Nat.nsmul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hn
  · have hNonempty : (univ : Finset A).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h,sum_empty] at hOrder
      omega
    have hValue₀ : values.Nonempty := hNonempty.image size
    obtain ⟨top,_,hTop⟩ := mem_image.mp (Finset.max'_mem values hValue₀)
    have hMax (x : A) : size x ≤ size top := by
      rw [hTop]
      exact Finset.le_max' values _ (mem_image_of_mem _ (mem_univ x))
    have hSum : (∑ x, size x) ≤ K*size top := by
      calc
        _ ≤ ∑ _x : A, size top := sum_le_sum (fun x _ => hMax x)
        _ = Fintype.card A * size top := by simp [sum_const,Nat.nsmul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hK
    refine ⟨top,(hCases top).resolve_left ?_,hMax,hSum⟩
    intro ht
    have hBound := ht.le.trans (hMono.monotone (show i ≤ K+1 by omega))
    exact (not_lt_of_ge (hSum.trans (Nat.mul_le_mul_left _ hBound))) hOrder

#print axioms scale_choose_naming_thresholds
#print axioms scale_choose_named_cells

end DLP.PaperC
