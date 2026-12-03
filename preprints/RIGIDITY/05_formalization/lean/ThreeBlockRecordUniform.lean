import ThreeBlockRecordEdgeExchange

namespace DLP.PaperC

open Finset
open scoped Classical

universe u

/-- One constant works for all incidence patterns on the fixed cell
and type alphabets. Types outside a cell have record zero. On a type
through the cell the degree equation supplies nonnegativity. -/
theorem record_balance_uniform_nonnegative {C L : Type*} [Fintype C] [Fintype L] :
    ∃ B : ℕ, ∀ (through : C → C → L → Bool) {V : Type u} [Fintype V]
      (cell : V → C) (adj : C → C → Bool) (_hNoLoop : ∀ c, adj c c = false)
      (diagram : Finset (Sym2 V)) (A : RecordEdgeLabeling cell adj through),
      (∀ a j, (¬∃ c, through (cell a) c j = true) → A.degrees a j = 0) →
      ∃ A' : RecordEdgeLabeling cell adj through,
        (∀ a b, s(a,b) ∈ diagram → A'.label a b = A.label a b) ∧
        (∀ a j, 0 ≤ A'.degrees a j) ∧
        (∀ a j, (¬∃ c, through (cell a) c j = true) → A'.degrees a j = 0) ∧
        (∀ c j, (∑ a ∈ recordCell cell c, A'.degrees a j) =
          ∑ a ∈ recordCell cell c, A.degrees a j) ∧
        (∀ a j, |(A'.degrees a j : ℝ) -
          (∑ b ∈ recordCell cell (cell a), (A.degrees b j : ℝ)) /
            ((recordCell cell (cell a)).card : ℝ)| ≤ ((diagram.card + 1) * B : ℕ)) := by
  choose bound hBound using
    fun through : C → C → L → Bool => record_balance_edge_labeling.{u} through
  let B := ∑ through : C → C → L → Bool, bound through
  refine ⟨B,?_⟩
  intro through V _ cell adj hNoLoop diagram A hInitial
  obtain ⟨P,hP,hCount,hWidth⟩ := hBound through cell adj hNoLoop diagram A
  let d (a : V) (j : L) : ℤ := if ∃ c, through (cell a) c j = true then P.degrees a j else 0
  have hRows (a : V) :
      RecordValidRow (through (cell a)) (recordNeighbors cell adj a) cell (P.label a) (d a) := by
    intro p
    have h := P.valid a p
    change (if through (cell a) p.1 p.2 then d a p.2 else 0) = _
    change (if through (cell a) p.1 p.2 then P.degrees a p.2 else 0) = _ at h
    by_cases hp : through (cell a) p.1 p.2 = true
    · simpa only [hp,ite_true,d,ite_eq_left (show ∃ c, through (cell a) c p.2 = true from ⟨p.1,hp⟩)] using h
    · rw [ite_eq_right hp] at h ⊢
      exact h
  let P' : RecordEdgeLabeling cell adj through := ⟨P.label,d,P.symmetric,hRows⟩
  have hBoundB : bound through ≤ B :=
    single_le_sum (fun g _ => Nat.zero_le (bound g)) (mem_univ through)
  have hLarger :
      (((diagram.card + 1) * bound through : ℕ) : ℝ) ≤
        (((diagram.card + 1) * B : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left (diagram.card + 1) hBoundB)
  refine ⟨P',hP,?_,?_,?_,?_⟩
  · intro a j
    change 0 ≤ d a j
    by_cases h : ∃ c, through (cell a) c j = true
    · obtain ⟨c,hc⟩ := h
      have hr := hRows a (c,j)
      change (if through (cell a) c j then d a j else 0) = _ at hr
      rw [ite_eq_left hc] at hr
      rw [hr]
      exact sum_nonneg (fun _ _ => by unfold recordLabelScore; split_ifs <;> omega)
    · simp [d,h]
  · intro a j h
    change d a j = 0
    simp [d,h]
  · intro c j
    change (∑ a ∈ recordCell cell c, d a j) = _
    by_cases h : ∃ v, through c v j = true
    · rw [← hCount c j]
      apply sum_congr rfl
      intro a ha
      have ha' := (mem_filter.mp ha).2
      simp [d,ha',h]
    · apply sum_congr rfl
      intro a ha
      have ha' := (mem_filter.mp ha).2
      have hv : ¬∃ v, through (cell a) v j = true := by simpa only [ha'] using h
      simp [d,hv,hInitial a j hv]
  · intro a j
    change |(d a j : ℝ) -
      (∑ b ∈ recordCell cell (cell a), (A.degrees b j : ℝ)) /
        ((recordCell cell (cell a)).card : ℝ)| ≤ _
    by_cases h : ∃ v, through (cell a) v j = true
    · simpa only [d,ite_eq_left h] using (hWidth a j).trans hLarger
    · have hz : (∑ b ∈ recordCell cell (cell a), (A.degrees b j : ℝ)) = 0 := by
        apply sum_eq_zero
        intro b hb
        have hb' := (mem_filter.mp hb).2
        simp [hInitial b j (by simpa only [hb'] using h)]
      simp only [d,ite_eq_right h,Int.cast_zero,hz,zero_div,sub_zero,abs_zero]
      exact Nat.cast_nonneg _

#print axioms record_balance_uniform_nonnegative

end DLP.PaperC
