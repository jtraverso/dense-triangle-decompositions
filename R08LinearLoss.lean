module

public import R08ExpectedJump
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

namespace DLP.Round8
open Finset

variable {E : Type*} [DecidableEq E]

def availableLoad (H : Finset (Finset E)) (w : Finset E → ℝ) (e : E) : ℝ :=
  ∑ T ∈ H.filter (fun T => e ∈ T), w T

/-- The load lost at a live resource. The loss is defined to be zero
when the chosen triangle kills that resource, since that process freezes. -/
noncomputable def liveLoadLoss (H : Finset (Finset E)) (w : Finset E → ℝ)
    (e : E) (C : Finset E) : ℝ := by
  classical
  exact ∑ T ∈ H.filter (fun T => e ∈ T ∧ e ∉ C ∧ ¬Disjoint T C), w T

/-- In a linear system, the unnormalized conditional loss sums over the
other resources of each triangle. On each of those rows exactly the
triangle itself is excluded by freezing on death. -/
theorem linear_live_load_loss (H : Finset (Finset E)) (w : Finset E → ℝ) (e : E)
    (hlin : ∀ T ∈ H, ∀ C ∈ H, T ≠ C → (T ∩ C).card ≤ 1) :
    (∑ C ∈ H, w C*liveLoadLoss H w e C) =
      ∑ T ∈ H.filter (fun T => e ∈ T), w T *
        (∑ f ∈ T.erase e, (availableLoad H w f-w T)) := by
  classical
  have hedge (T C : Finset E) (hT : T ∈ H) (hC : C ∈ H) (he : e ∈ T) :
      (if e ∉ C ∧ ¬Disjoint T C then w C else 0) =
        ∑ f ∈ T.erase e, (if f ∈ C ∧ e ∉ C then w C else 0) := by
    by_cases heC : e ∈ C
    · simp [heC]
    by_cases hdisj : Disjoint T C
    · rw [ite_eq_right (fun h => h.2 hdisj)]
      symm
      apply sum_eq_zero
      intro f hf
      exact ite_eq_right (fun h => (Finset.disjoint_left.mp hdisj (mem_of_mem_erase hf)) h.1)
    · have hTC : T ≠ C := fun h => heC (h ▸ he)
      obtain ⟨f,hfT,hfC⟩ := not_disjoint_iff.mp hdisj
      have hfe : f ≠ e := fun h => heC (h ▸ hfC)
      rw [ite_eq_left ⟨heC,hdisj⟩,sum_eq_single_of_mem f (mem_erase.mpr ⟨hfe,hfT⟩)]
      · exact (ite_eq_left ⟨hfC,heC⟩).symm
      · intro g hg hgf
        apply ite_eq_right
        intro hgC
        exact hgf (card_le_one.mp (hlin T hT C hC hTC)
          g (mem_inter.mpr ⟨mem_of_mem_erase hg,hgC.1⟩) f (mem_inter.mpr ⟨hfT,hfC⟩))
  have hrow (T : Finset E) (hT : T ∈ H) (he : e ∈ T) (f : E) (hf : f ∈ T.erase e) :
      (∑ C ∈ H, (if f ∈ C ∧ e ∉ C then w C else 0)) = availableLoad H w f-w T := by
    have hT' : T ∈ H.filter (fun C => f ∈ C) := mem_filter.mpr ⟨hT,mem_of_mem_erase hf⟩
    have hfne := (mem_erase.mp hf).1
    have heq : (H.filter (fun C => f ∈ C ∧ e ∉ C)) =
        (H.filter (fun C => f ∈ C)).erase T := by
      ext C
      simp only [mem_filter,mem_erase]
      constructor
      · rintro ⟨hC,hfC,heC⟩
        exact ⟨fun h => heC (h.symm ▸ he),hC,hfC⟩
      · rintro ⟨hCT,hC,hfC⟩
        refine ⟨hC,hfC,?_⟩
        intro heC
        exact hfne (card_le_one.mp (hlin T hT C hC hCT.symm)
          f (mem_inter.mpr ⟨mem_of_mem_erase hf,hfC⟩) e (mem_inter.mpr ⟨he,heC⟩))
    rw [← sum_filter,heq,availableLoad,sum_erase_eq_sub hT']
  calc
    _ = ∑ C ∈ H, ∑ T ∈ H, (if e ∈ T ∧ e ∉ C ∧ ¬Disjoint T C then w C*w T else 0) := by
      apply sum_congr rfl
      intro C _
      simp only [liveLoadLoss,mul_sum,sum_filter]
      exact sum_congr rfl (fun T _ => by split <;> simp)
    _ = ∑ T ∈ H, ∑ C ∈ H, (if e ∈ T ∧ e ∉ C ∧ ¬Disjoint T C then w C*w T else 0) :=
      sum_comm
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro T hT
      by_cases he : e ∈ T
      · rw [ite_eq_left he]
        calc
          _ = w T * ∑ C ∈ H, (if e ∉ C ∧ ¬Disjoint T C then w C else 0) := by
            rw [mul_sum]
            exact sum_congr rfl (fun C _ => by simp only [he,true_and,mul_ite,mul_zero]; split <;> ring)
          _ = w T * ∑ C ∈ H, ∑ f ∈ T.erase e, (if f ∈ C ∧ e ∉ C then w C else 0) := by
            congr 1
            exact sum_congr rfl (fun C hC => hedge T C hT hC he)
          _ = _ := by
            rw [sum_comm]
            congr 1
            exact sum_congr rfl (fun f hf => hrow T hT he f hf)
      · simp [he]

/-- With a diffuse weight bound, one live loss is at most the weight
bound times the size of the selected triangle. -/
theorem live_load_loss_le (H : Finset (Finset E)) (w : Finset E → ℝ)
    (e : E) (C : Finset E) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ T ∈ H, w T ≤ B)
    (hlin : ∀ T ∈ H, ∀ U ∈ H, T ≠ U → (T ∩ U).card ≤ 1) :
    liveLoadLoss H w e C ≤ (C.card : ℝ)*B := by
  classical
  by_cases he : e ∈ C
  · simp only [liveLoadLoss,he,not_true_eq_false,false_and,and_false,filter_false,sum_empty]
    positivity
  · let S := H.filter (fun T => e ∈ T ∧ e ∉ C ∧ ¬Disjoint T C)
    have hhit (T : Finset E) (hT : T ∈ S) : ∃ f, f ∈ T ∧ f ∈ C :=
      not_disjoint_iff.mp (mem_filter.mp hT).2.2.2
    let f (T : Finset E) : E := if h : T ∈ S then Classical.choose (hhit T h) else e
    have hf (T : Finset E) (hT : T ∈ S) : f T ∈ T ∧ f T ∈ C := by
      simpa only [f,dite_eq_left hT] using Classical.choose_spec (hhit T hT)
    have hc : S.card ≤ C.card := by
      apply card_le_card_of_injOn f (fun T hT => (hf T hT).2)
      intro T hT U hU h
      have hTC := mem_filter.mp hT
      have hUC := mem_filter.mp hU
      by_contra hne
      have he' : e ∈ T ∩ U := mem_inter.mpr ⟨hTC.2.1,hUC.2.1⟩
      have hf' : f T ∈ T ∩ U := mem_inter.mpr ⟨(hf T hT).1,h.symm ▸ (hf U hU).1⟩
      exact he ((card_le_one.mp (hlin T hTC.1 U hUC.1 hne) e he' (f T) hf') ▸ (hf T hT).2)
    change (∑ T ∈ S, w T) ≤ _
    calc
      _ ≤ ∑ _ ∈ S, B := sum_le_sum (fun T hT => hw T (mem_filter.mp hT).1)
      _ = (S.card : ℝ)*B := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hB

end DLP.Round8

#print axioms DLP.Round8.linear_live_load_loss
#print axioms DLP.Round8.live_load_loss_le
