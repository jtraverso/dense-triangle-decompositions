module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

namespace DLP.PaperC

/-- A common neighbor in the link of two same-color vertices makes the
difference of their edge weights independent of the common vertex. -/
theorem common_link_annihilator_diff
    {V G : Type*} [AddCommGroup G] (allowed : V → V → V → Prop)
    (w : V → V → G) (x y : V) (common : V → Prop)
    (hzero : ∀ p q r, allowed p q r → w p q + w p r + w q r = 0)
    (hlink : ∀ {u v}, common u → common v →
      ∃ z, common z ∧ allowed x u z ∧ allowed y u z ∧ allowed x v z ∧ allowed y v z)
    {u v : V} (hu : common u) (hv : common v) :
    w x u - w y u = w x v - w y v ∧ (2 : ℕ) • (w x u - w y u) = 0 := by
  let d (a : V) := w x a - w y a
  have edge (a z : V) (hx : allowed x a z) (hy : allowed y a z) : d a + d z = 0 := by
    calc
      d a + d z = (w x a + w x z + w a z) - (w y a + w y z + w a z) := by
        dsimp [d]
        abel
      _ = 0 := by rw [hzero _ _ _ hx, hzero _ _ _ hy, sub_self]
  have const (a b : V) (ha : common a) (hb : common b) : d a = d b := by
    obtain ⟨z, _, hxa, hya, hxb, hyb⟩ := hlink ha hb
    have hab : d a + d z = d b + d z := (edge a z hxa hya).trans (edge b z hxb hyb).symm
    exact add_right_cancel hab
  refine ⟨const u v hu hv, ?_⟩
  obtain ⟨z, hz, hxu, hyu, _, _⟩ := hlink hu hu
  change (2 : ℕ) • d u = 0
  calc
    (2 : ℕ) • d u = d u + d u := two_nsmul _
    _ = d u + d z := congrArg (d u + ·) (const u z hu hz)
    _ = 0 := edge u z hxu hyu

/-- In an annihilator of the permitted color types, the full color-pair
charge is four times the zero-zero charge, whose order divides six. -/
theorem lee_charge_sum
    {G : Type*} [AddCommGroup G] (a b₁ b₂ b₃ c₁ c₂ c₃ d₁₂ d₁₃ d₂₃ : G)
    (hb₁ : (2 : ℕ) • b₁ = -a) (hb₂ : (2 : ℕ) • b₂ = -a) (hb₃ : (2 : ℕ) • b₃ = -a)
    (hd₁₂ : d₁₂ = -b₁ - b₂) (hd₁₃ : d₁₃ = -b₁ - b₃) (hd₂₃ : d₂₃ = -b₂ - b₃)
    (hiii : (3 : ℕ) • c₁ = 0)
    (hc₁ : c₁ + (2 : ℕ) • d₁₂ = 0)
    (hc₂ : c₂ + (2 : ℕ) • d₁₂ = 0)
    (hc₃ : c₃ + (2 : ℕ) • d₁₃ = 0) :
    a + c₁ + c₂ + c₃ + (2 : ℕ) • (b₁ + b₂ + b₃ + d₁₂ + d₁₃ + d₂₃) = (4 : ℕ) • a ∧
      (6 : ℕ) • a = 0 := by
  have h₂d₁₂ : (2 : ℕ) • d₁₂ = (2 : ℕ) • a := by
    calc
      (2 : ℕ) • d₁₂ = -((2 : ℕ) • b₁) - (2 : ℕ) • b₂ := by rw [hd₁₂]; abel
      _ = _ := by rw [hb₁, hb₂]; abel
  have h₂d₁₃ : (2 : ℕ) • d₁₃ = (2 : ℕ) • a := by
    calc
      (2 : ℕ) • d₁₃ = -((2 : ℕ) • b₁) - (2 : ℕ) • b₃ := by rw [hd₁₃]; abel
      _ = _ := by rw [hb₁, hb₃]; abel
  have c₁_eq : c₁ = -((2 : ℕ) • a) := by
    rw [h₂d₁₂] at hc₁
    exact eq_neg_of_add_eq_zero_left hc₁
  have c₂_eq : c₂ = -((2 : ℕ) • a) := by
    rw [h₂d₁₂] at hc₂
    exact eq_neg_of_add_eq_zero_left hc₂
  have c₃_eq : c₃ = -((2 : ℕ) • a) := by
    rw [h₂d₁₃] at hc₃
    exact eq_neg_of_add_eq_zero_left hc₃
  have hsumC : c₁ + c₂ + c₃ = 0 := by
    rw [c₂_eq, c₃_eq, ← c₁_eq]
    calc
      _ = (3 : ℕ) • c₁ := by abel
      _ = 0 := hiii
  constructor
  · calc
      _ = a + (c₁ + c₂ + c₃) - (2 : ℕ) • b₁ - (2 : ℕ) • b₂ - (2 : ℕ) • b₃ := by
        rw [hd₁₂, hd₁₃, hd₂₃]
        abel
      _ = _ := by rw [hsumC, hb₁, hb₂, hb₃]; abel
  · calc
      (6 : ℕ) • a = -((3 : ℕ) • c₁) := by rw [c₁_eq]; abel
      _ = 0 := by rw [hiii, neg_zero]

/-- Ordinary divisibility and the Lee character kill the order-twelve
color coefficient. The zero-class cut contributes an even signed mass. -/
theorem lee_coefficient_multiple_twelve
    (zeroInternal zeroCross positiveInternal positiveCross : ℤ)
    (hthree : 3 ∣ zeroInternal + zeroCross + positiveInternal + positiveCross)
    (hcut : 2 ∣ zeroCross)
    (hlee : 4 ∣ 2 * zeroInternal - zeroCross + 2 * positiveCross) :
    12 ∣ -2 * zeroInternal + zeroCross + 4 * positiveInternal - 2 * positiveCross := by
  omega

namespace OctahedralHinge

/-- Vertices u,v,a,b,x,y are indexed 0,1,2,3,4,5. -/
def pair (i j : Fin 6) : Fin 6 × Fin 6 := (min i j, max i j)

def triangle (i j k : Fin 6) : List (Fin 6 × Fin 6) := [pair i j, pair i k, pair j k]

def base : Finset (Fin 6 × Fin 6) :=
  {pair 0 5, pair 1 4, pair 4 5, pair 2 4, pair 3 4, pair 2 5, pair 3 5}

def modeA : List (Fin 6 × Fin 6) :=
  triangle 0 5 2 ++ triangle 4 1 2 ++ triangle 4 5 3

def modeB : List (Fin 6 × Fin 6) :=
  triangle 0 5 3 ++ triangle 4 1 3 ++ triangle 4 5 2

theorem modes_are_partitions :
    modeA.Nodup ∧ modeB.Nodup ∧
      modeA.toFinset = insert (pair 0 2) (insert (pair 1 2) base) ∧
      modeB.toFinset = insert (pair 0 3) (insert (pair 1 3) base) := by decide

end OctahedralHinge

#print axioms common_link_annihilator_diff
#print axioms lee_charge_sum
#print axioms lee_coefficient_multiple_twelve
#print axioms OctahedralHinge.modes_are_partitions

end DLP.PaperC
