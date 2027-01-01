module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

@[expose] public section

/-! Uncompiled Lean candidates for the local algebra and parity bookkeeping.
The mathematical proof in ROUND15_PROOF.md still needs the graph, lattice,
placement, and stochastic adapters. Do not include this file in a verified
release until `lake env lean` and the axiom audit actually succeed. -/
namespace DLP.Round15

open Finset

/-- The opposite-edge identity in a K4, coordinate-free. -/
theorem opposite_edge_identity {M : Type*} [AddCommGroup M]
    (ab ac ad bc bd cd : M) :
    (ab + ac + bc) + (ab + ad + bd) - (ac + ad + cd) - (bc + bd + cd) =
      (2 : ℤ) • (ab - cd) := by
  abel

/-- The even-lattice expansion of R15 §2. The summand at the base edge is zero,
so keeping it in the sum gives the same representation as erasing it. -/
theorem even_lattice_expansion {E M : Type*} [Fintype E] [AddCommGroup M]
    (u : E → M) (e₀ : E) (z : E → ℤ) (q : ℤ) (hq : (∑ e, z e) = 3 * q) :
    (∑ e, z e • ((2 : ℤ) • (u e - u e₀))) + q • ((6 : ℤ) • u e₀) =
      (2 : ℤ) • ∑ e, z e • u e := by
  calc
    _ = (∑ e, (2 : ℤ) • (z e • u e)) - (∑ e, (2 : ℤ) • (z e • u e₀)) +
        q • ((6 : ℤ) • u e₀) := by
      rw [← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      rw [smul_sub]
      module
    _ = _ := by
      rw [← Finset.smul_sum, ← Finset.smul_sum, ← Finset.sum_smul, hq]
      module

/-- The six-edge pair gadget from R14. The terms are edge vectors,
not independent vertices or formal color counts. -/
theorem pair_gadget_identity {M : Type*} [AddCommGroup M]
    (ab ac bc ay az yz xb xc xy xz bz cy : M) :
    (xb + xz + bz) + (xy + xc + cy) + (ab + ac + bc) + (ay + az + yz) =
      (ab + az + bz) + (ay + ac + cy) + (xb + xc + bc) + (xy + xz + yz) := by
  abel

/-- Literal physical template on the six distinct roots and auxiliaries.
The incidence counts include every two-set of the ambient six vertices. -/
def pairOff : List (Finset (Fin 6)) := [{3,1,5}, {3,4,2}]
def pairOn : List (Finset (Fin 6)) := [{0,1,5}, {0,4,2}, {3,1,2}, {3,4,5}]
def pairRoots : List (Finset (Fin 6)) := [{0,1,2}, {0,4,5}]
def countPair (ts : List (Finset (Fin 6))) (e : Finset (Fin 6)) : ℕ :=
  (ts.filter (fun t => decide (e ∈ t.powersetCard 2))).length

/-- Equality of edge multiplicities, and no repetition in either mode. -/
theorem pair_template_partition :
    ∀ e : Finset (Fin 6),
      countPair pairOn e = countPair pairOff e + countPair pairRoots e ∧
      countPair pairOn e ≤ 1 := by
  decide

/-- Exchanging the two roots carries each mode to itself as a set of faces. -/
theorem pair_template_swap :
    let swapRoots : Fin 6 ≃ Fin 6 := (Equiv.swap 1 4).trans (Equiv.swap 2 5)
    (pairOff.map (Finset.map swapRoots.toEmbedding)).toFinset = pairOff.toFinset ∧
    (pairOn.map (Finset.map swapRoots.toEmbedding)).toFinset = pairOn.toFinset := by
  decide

/-- An even carry is invisible to a mod-two bit. -/
theorem carry_cast (u v w c : ℤ) (h : u + v = w + 2*c) :
    (u : ZMod 2) + (v : ZMod 2) = (w : ZMod 2) := by
  have hh := congrArg (fun z : ℤ => (z : ZMod 2)) h
  have htwo : (2 : ZMod 2) = 0 := by decide
  push_cast at hh
  simpa [htwo] using hh

/-- Summation of the same carry relation against arbitrary bits. -/
theorem carry_sum {I : Type*} [Fintype I]
    (u v w c : I → ℤ) (b : I → ZMod 2)
    (h : ∀ i, u i + v i = w i + 2*c i) :
    (∑ i, (u i : ZMod 2)*b i) + (∑ i, (v i : ZMod 2)*b i) =
      ∑ i, (w i : ZMod 2)*b i := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, carry_cast (u i) (v i) (w i) (c i) (h i)]

/-- Every cell has zero or two roots to cover. -/
theorem parity_cell (s x : ℕ) (hs : s ≤ 1) (hx : x ≤ 1) :
    let y := (s + 1 + x) % 2
    s + (1-x) + y = 0 ∨ s + (1-x) + y = 2 := by
  dsimp
  omega

/-- The relation sizes and the physical switch edge bound. -/
theorem certificate_budgets :
    (7 + 15*30 : ℕ) = 457 ∧
    2*457 + 15*18 = 1184 ∧
    1+3*457+15*(3+3*9) = 1822 ∧
    457+15*10 = 607 ∧
    1266*1822 = 2306652 := by norm_num

/-- Uniform margins on the whole closed optimized DLP triangle. -/
theorem density_margins (d₁ d₂ : ℝ) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (h : 637*d₁+500*d₂ ≤ 137) :
    1-2*d₁-d₂ ≥ 11/20 ∧
    1-4*d₁-3*d₂ ≥ 89/637 ∧
    2-8*d₁-7*d₂ ≥ 41/500 ∧
    1-4*d₁ ≥ 89/637 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The published closed triangle lies strictly inside the optimized domain. -/
theorem published_region_slack {d₁ d₂ : ℝ} (h₁ : 0 ≤ d₁)
    (h : d₁ / (21 / 100) + d₂ / (27 / 100) ≤ 1) :
    637 * d₁ + 500 * d₂ ≤ 137 * (1 - 2 / 137) := by
  linarith

/-- The quotient step of R14 §5.1 once ordinary triangles are known to span
and every generator in the quotient has class zero or the same involution. -/
theorem card_le_two_of_generators {Q : Type*} [AddCommGroup Q]
    (S : Set Q) (hspan : AddSubgroup.closure S = ⊤) (g : Q) (hg : g + g = 0)
    (hS : ∀ q ∈ S, q = 0 ∨ q = g) : Finite Q ∧ Nat.card Q ≤ 2 := by
  classical
  have hneg : -g = g := by
    calc
      -g = -g + (g + g) := by simp [hg]
      _ = g := by abel
  let K : AddSubgroup Q :=
    { carrier := {q | q = 0 ∨ q = g}
      zero_mem' := Or.inl rfl
      add_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [hg]
      neg_mem' := by rintro _ (rfl | rfl) <;> simp [hneg] }
  have hle : (⊤ : AddSubgroup Q) ≤ K := by
    rw [← hspan]
    exact (AddSubgroup.closure_le K).mpr hS
  have hclass (q : Q) : q = 0 ∨ q = g := hle (show q ∈ (⊤ : AddSubgroup Q) by simp)
  let bit (q : Q) : Bool := if q = 0 then false else true
  have hbit : Function.Injective bit := by
    intro x y hxy
    by_cases hx : x = 0
    · have hy : y = 0 := by simpa [bit, hx] using hxy.symm
      exact hx.trans hy.symm
    · have hy : y ≠ 0 := by
        intro he
        simp [bit, hx, he] at hxy
      exact ((hclass x).resolve_left hx).trans ((hclass y).resolve_left hy).symm
  exact ⟨Finite.of_injective bit hbit, by simpa using Nat.card_le_card_of_injective bit hbit⟩

end DLP.Round15

#print axioms DLP.Round15.opposite_edge_identity
#print axioms DLP.Round15.even_lattice_expansion
#print axioms DLP.Round15.pair_gadget_identity
#print axioms DLP.Round15.pair_template_partition
#print axioms DLP.Round15.pair_template_swap
#print axioms DLP.Round15.carry_cast
#print axioms DLP.Round15.carry_sum
#print axioms DLP.Round15.parity_cell
#print axioms DLP.Round15.certificate_budgets
#print axioms DLP.Round15.density_margins
#print axioms DLP.Round15.published_region_slack
#print axioms DLP.Round15.card_le_two_of_generators
