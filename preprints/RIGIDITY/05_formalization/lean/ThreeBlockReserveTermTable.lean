import ThreeBlockReserveTransfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace DLP.PaperC

open Finset

/-- Four clean octahedral faces, three wedges, and six repair terms for
each wedge. The first three vertex indices are the original vertices. -/
abbrev ReserveReplacementTerm := Fin 4 ⊕ (Fin 3 ⊕ (Fin 3 × Fin 6))

def reserveCleanSlots : Fin 4 → Fin 3 → Fin 15 :=
  ![![3,4,5], ![0,4,5], ![3,1,5], ![3,4,2]]

def reserveWedgeSlots : Fin 3 → Fin 3 → Fin 15 :=
  ![![0,1,5], ![0,2,4], ![1,2,3]]

/-- Each row lists the canonical completion followed by its two clones.
The slots are distinct from the three octahedral draw slots 3, 4 and 5. -/
def reserveRepairSlots : Fin 3 → Fin 3 → Fin 15 :=
  ![![6,7,8], ![9,10,11], ![12,13,14]]

def reserveReplacementSlots : ReserveReplacementTerm → Fin 3 → Fin 15
  | .inl j => reserveCleanSlots j
  | .inr (.inl i) => reserveWedgeSlots i
  | .inr (.inr (i,j)) =>
    let a := reserveWedgeSlots i 0
    let b := reserveWedgeSlots i 1
    let z := reserveWedgeSlots i 2
    let c := reserveRepairSlots i 0
    let x := reserveRepairSlots i 1
    let y := reserveRepairSlots i 2
    ![![a,y,z], ![x,b,z], ![x,y,c], ![a,y,c], ![x,b,c], ![x,y,z]] j

def reserveReplacementSign (missing : Fin 3 → Bool) : ReserveReplacementTerm → ℤ
  | .inl j => if j = 0 then 1 else -1
  | .inr (.inl i) => if missing i then 0 else 1
  | .inr (.inr (i,j)) => if missing i then (if j.val < 3 then 1 else -1) else 0

set_option maxRecDepth 20000 in
/-- A term reads three different slots, so a sampled vertex cannot be
counted twice in its probability estimate. -/
theorem reserve_replacement_slots_injective :
    ∀ j : ReserveReplacementTerm, Function.Injective (reserveReplacementSlots j) := by
  decide

/-- The four octahedral terms and at most three six-term repairs telescope
to the original triangle minus its canonical missing-edge columns. -/
theorem reserve_replacement_table_boundary {V : Type*} (w : V → V → ℝ)
    (hSymm : ∀ u v, w u v = w v u) (v : Fin 15 → V) (missing : Fin 3 → Bool) :
    (∑ j : ReserveReplacementTerm, (reserveReplacementSign missing j : ℝ) *
      triangleCharge w (v (reserveReplacementSlots j 0)) (v (reserveReplacementSlots j 1))
        (v (reserveReplacementSlots j 2))) =
      triangleCharge w (v 0) (v 1) (v 2) -
        ∑ i : Fin 3, if missing i then
          triangleCharge w (v (reserveWedgeSlots i 0)) (v (reserveWedgeSlots i 1))
            (v (reserveRepairSlots i 0)) else 0 := by
  let q (i j k : Fin 15) := triangleCharge w (v i) (v j) (v k)
  have hw (i : Fin 3) :
      (reserveReplacementSign missing (.inr (.inl i)) : ℝ) *
          q (reserveWedgeSlots i 0) (reserveWedgeSlots i 1) (reserveWedgeSlots i 2) +
        (∑ j : Fin 6, (reserveReplacementSign missing (.inr (.inr (i,j))) : ℝ) *
          q (reserveReplacementSlots (.inr (.inr (i,j))) 0)
            (reserveReplacementSlots (.inr (.inr (i,j))) 1)
            (reserveReplacementSlots (.inr (.inr (i,j))) 2)) =
      q (reserveWedgeSlots i 0) (reserveWedgeSlots i 1) (reserveWedgeSlots i 2) -
        (if missing i then q (reserveWedgeSlots i 0) (reserveWedgeSlots i 1)
          (reserveRepairSlots i 0) else 0) := by
    cases h : missing i
    · simp [reserveReplacementSign, h]
    · simp only [reserveReplacementSign, h, ite_true, Int.cast_zero, zero_mul, zero_add]
      rw [canonical_triangle_charge_exchange w _ _ _ _ (v (reserveRepairSlots i 1))
        (v (reserveRepairSlots i 2))]
      norm_num [q, Fin.sum_univ_succ, reserveReplacementSlots]
      ring
  have hclean :
      (∑ j : Fin 4, (reserveReplacementSign missing (.inl j) : ℝ) *
        q (reserveCleanSlots j 0) (reserveCleanSlots j 1) (reserveCleanSlots j 2)) +
        (∑ i : Fin 3, q (reserveWedgeSlots i 0) (reserveWedgeSlots i 1)
          (reserveWedgeSlots i 2)) = q 0 1 2 := by
    norm_num [reserveReplacementSign, reserveCleanSlots, reserveWedgeSlots, q,
      Fin.sum_univ_succ]
    have h₁ : q 0 2 4 = q 0 4 2 := by
      simp only [q, triangleCharge, hSymm (v 2) (v 4)]
      ring
    have h₂ : q 1 2 3 = q 3 1 2 := by
      simp only [q, triangleCharge, hSymm (v 1) (v 3), hSymm (v 2) (v 3)]
      ring
    unfold q at h₁ h₂
    rw [h₁, h₂, octahedral_charge_exchange w (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)]
    ring
  change (∑ j : ReserveReplacementTerm, (reserveReplacementSign missing j : ℝ) *
    q (reserveReplacementSlots j 0) (reserveReplacementSlots j 1)
      (reserveReplacementSlots j 2)) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hcombine :
      ((∑ i : Fin 3, (reserveReplacementSign missing (.inr (.inl i)) : ℝ) *
        q (reserveReplacementSlots (.inr (.inl i)) 0) (reserveReplacementSlots (.inr (.inl i)) 1)
          (reserveReplacementSlots (.inr (.inl i)) 2)) +
        (∑ i : Fin 3, ∑ j : Fin 6, (reserveReplacementSign missing (.inr (.inr (i,j))) : ℝ) *
          q (reserveReplacementSlots (.inr (.inr (i,j))) 0)
            (reserveReplacementSlots (.inr (.inr (i,j))) 1)
            (reserveReplacementSlots (.inr (.inr (i,j))) 2))) =
      ∑ i : Fin 3, (q (reserveWedgeSlots i 0) (reserveWedgeSlots i 1) (reserveWedgeSlots i 2) -
        if missing i then q (reserveWedgeSlots i 0) (reserveWedgeSlots i 1)
          (reserveRepairSlots i 0) else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => hw i)
  rw [hcombine, sum_sub_distrib, ← add_sub_assoc]
  exact congrArg (fun a : ℝ => a - ∑ i : Fin 3, if missing i then
    q (reserveWedgeSlots i 0) (reserveWedgeSlots i 1) (reserveRepairSlots i 0) else 0) hclean

#print axioms reserve_replacement_slots_injective
#print axioms reserve_replacement_table_boundary

end DLP.PaperC
