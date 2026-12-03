import ThreeBlockReserveSlotEvents
import ThreeBlockReserveCanonicalMean

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V : Type*} [Fintype V]

private theorem reserve_draw_paths_length {k : ℕ} {path : List V}
    (h : path ∈ reserve_draw_paths k) : path.length = k := by
  induction k generalizing path with
  | zero =>
    simpa [reserve_draw_paths] using h
  | succ k ih =>
    obtain ⟨⟨a,rest⟩, hp, rfl⟩ := mem_image.mp (by simpa only [reserve_draw_paths] using h)
    rw [List.length_cons, ih (mem_product.mp hp).2]

def reserveCanonicalPosition : Fin 3 → Fin 12 := ![3,6,9]

def reserveWedgeRoots : Fin 3 → Fin 2 → Fin 3 := ![![0,1], ![0,2], ![1,2]]

private theorem reserve_canonical_position :
    ∀ i, reserveRepairSlots i 0 = finSumFinEquiv (.inr (reserveCanonicalPosition i)) := by
  decide

private theorem reserve_wedge_left :
    ∀ i, reserveWedgeSlots i 0 =
      finSumFinEquiv (.inl (reserveWedgeRoots i 0) : Fin 3 ⊕ Fin 12) := by
  decide

private theorem reserve_wedge_right :
    ∀ i, reserveWedgeSlots i 1 =
      finSumFinEquiv (.inl (reserveWedgeRoots i 1) : Fin 3 ⊕ Fin 12) := by
  decide

omit [Fintype V] in
private theorem reserve_path_slots_root (t : Fin 3 → V) (p : List V) (i : Fin 3) :
    reservePathSlots t p (finSumFinEquiv (.inl i : Fin 3 ⊕ Fin 12)) = t i := by
  simp [reservePathSlots, reserveSlotRead]

/-- The actual table, averaged over any legal clone schedule, preserves
the full boundary minus the mean canonical columns. The mean for a
missing edge depends only on its candidate pool. -/
theorem reserve_ordered_table_expected_boundary (w : V → V → ℝ)
    (hSymm : ∀ a b, w a b = w b a) (surviving : Finset (Fin 3 → V))
    (missing : (Fin 3 → V) → Fin 3 → Bool) (t : Fin 3 → V)
    (pool : List V → Finset V) (C : Fin 3 → Finset V)
    (hPool : ∀ h, 0 < (pool h).card)
    (hCanonical : ∀ i, missing t i → ∀ h,
      h.length = (reserveCanonicalPosition i).val → pool h = C i)
    (hLive : ∀ p ∈ reserve_draw_paths 12, reserve_joint_weight (reserve_uniform_draw pool) [] p ≠ 0 →
      ∀ j, reserveReplacementSign (missing t) j ≠ 0 →
        reservePathSlots t p ∘ reserveReplacementSlots j ∈ surviving) :
    (∑ out ∈ surviving, (∑ j : ReserveReplacementTerm,
      reservePathMean (reserve_uniform_draw pool) 12 (reserveOrderedTerm missing out j t)) *
      triangleCharge w (out 0) (out 1) (out 2)) =
      triangleCharge w (t 0) (t 1) (t 2) -
      ∑ i : Fin 3, if missing t i then ∑ a ∈ C i,
        (1 / ((C i).card : ℝ)) * triangleCharge w (t (reserveWedgeRoots i 0))
          (t (reserveWedgeRoots i 1)) a else 0 := by
  let draw := reserve_uniform_draw pool
  let virt (i : Fin 3) (p : List V) :=
    triangleCharge w (t (reserveWedgeRoots i 0)) (t (reserveWedgeRoots i 1))
      (p[(reserveCanonicalPosition i).val]?.getD (t 0))
  have hroot₀ (p : List V) : reservePathSlots t p 0 = t 0 := reserve_path_slots_root t p 0
  have hroot₁ (p : List V) : reservePathSlots t p 1 = t 1 := reserve_path_slots_root t p 1
  have hroot₂ (p : List V) : reservePathSlots t p 2 = t 2 := reserve_path_slots_root t p 2
  have hvirt (i : Fin 3) (p : List V) :
      triangleCharge w (reservePathSlots t p (reserveWedgeSlots i 0))
        (reservePathSlots t p (reserveWedgeSlots i 1))
        (reservePathSlots t p (reserveRepairSlots i 0)) = virt i p := by
    rw [reserve_wedge_left, reserve_wedge_right, reserve_path_slots_root, reserve_path_slots_root,
      reserve_canonical_position]
    simp [virt, reservePathSlots, reserveSlotRead]
  have hColumn (out : Fin 3 → V) :
      (∑ j : ReserveReplacementTerm, reservePathMean draw 12 (reserveOrderedTerm missing out j t)) =
      reservePathMean draw 12 (fun p => ∑ j : ReserveReplacementTerm, reserveOrderedTerm missing out j t p) := by
    simp only [reservePathMean, mul_sum]
    exact sum_comm
  change (∑ out ∈ surviving, (∑ j : ReserveReplacementTerm,
    reservePathMean draw 12 (reserveOrderedTerm missing out j t)) *
      triangleCharge w (out 0) (out 1) (out 2)) = _
  simp_rw [hColumn]
  calc
    _ = ∑ p ∈ reserve_draw_paths 12, reserve_joint_weight draw [] p *
        (∑ out ∈ surviving, (∑ j : ReserveReplacementTerm, reserveOrderedTerm missing out j t p) *
          triangleCharge w (out 0) (out 1) (out 2)) := by
      simp only [reservePathMean, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    _ = ∑ p ∈ reserve_draw_paths 12, reserve_joint_weight draw [] p *
        (triangleCharge w (t 0) (t 1) (t 2) - ∑ i : Fin 3, if missing t i then virt i p else 0) := by
      apply sum_congr rfl
      intro p hp
      by_cases hz : reserve_joint_weight draw [] p = 0
      · simp [hz]
      · rw [reserve_ordered_table_path_boundary w hSymm surviving missing t p
          (reserve_draw_paths_length hp) (hLive p hp hz)]
        simp only [hroot₀, hroot₁, hroot₂, hvirt]
    _ = _ := by
      simp_rw [mul_sub, sum_sub_distrib]
      rw [← sum_mul, reserve_joint_weight_sum draw (reserve_uniform_draw_normalized pool hPool),
        one_mul]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases hi : missing t i
      · simp only [ite_eq_left hi, virt]
        exact reserve_canonical_pool_mean pool hPool (C i)
          (fun a => triangleCharge w (t (reserveWedgeRoots i 0))
            (t (reserveWedgeRoots i 1)) (a.getD (t 0))) _ _
          (reserveCanonicalPosition i).isLt (hCanonical i hi)
      · simp [hi]

#print axioms reserve_ordered_table_expected_boundary

end

end DLP.PaperC
