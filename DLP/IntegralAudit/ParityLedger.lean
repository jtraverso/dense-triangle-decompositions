module

public import DLP.IntegralAudit.IncidenceAssembly

@[expose] public section

/-! R16 candidate: local parity ledger and universal cancellation at chain
interfaces.  No stochastic or density lemma is assumed by these statements. -/
namespace DLP.IntegralAudit
open Finset

/-- Boolean version of R14's recurrence y=(s+1+x) mod 2. -/
def carry : Bool → Bool → Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

def bit (x : Bool) : ℕ := if x then 1 else 0

theorem carry_bit (s x : Bool) : bit (carry s x) = (bit s + 1 + bit x) % 2 := by
  cases s <;> cases x <;> decide

theorem even_cell (s x : Bool) :
    bit s + bit (!x) + bit (carry s x) = 0 ∨
    bit s + bit (!x) + bit (carry s x) = 2 := by
  cases s <;> cases x <;> decide

def endBit (x : Bool) : List Bool → Bool
  | [] => x
  | s :: ss => endBit (carry s x) ss

def activeCount : List Bool → ℕ
  | [] => 0
  | s :: ss => bit s + activeCount ss

theorem endBit_mod (ss : List Bool) (x : Bool) :
    bit (endBit x ss) = (bit x + ss.length + activeCount ss) % 2 := by
  induction ss generalizing x with
  | nil => cases x <;> decide
  | cons s ss ih =>
    simp only [endBit, List.length_cons, activeCount, ih, carry_bit]
    omega

theorem boundary_closed (ss : List Bool) (hodd : ss.length % 2 = 1)
    (heven : activeCount ss % 2 = 0) : endBit true ss = false := by
  have hh := endBit_mod ss true
  cases h : endBit true ss <;> simp [h, bit] at hh ⊢
  omega

/-- Each internal interface contributes precisely one copy between the
previous cell's right mode and the following cell's left mode. -/
theorem interface_once {E : Type*} (u : E → ℕ) (x : Bool) :
    take x u + take (!x) u = u := take_complement x u

/-- The aggregate interface ledger for a chain of r+1 cells.  This is valid
for arbitrary interface load vectors, without requiring different catalogue
modes to have disjoint roots.  Boundary roots are omitted by the endpoint bits. -/
theorem chain_interfaces {E : Type*} (v : ℕ → E → ℕ) (x : ℕ → Bool) (r : ℕ) :
    (∑ i ∈ range (r+1), (take (!(x i)) (v i) + take (x (i+1)) (v (i+1)))) =
      take (!(x 0)) (v 0) + (∑ i ∈ range r, v (i+1)) + take (x (r+1)) (v (r+1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    calc
      _ = take (!(x 0)) (v 0) + (∑ i ∈ range r, v (i+1)) +
          (take (x (r+1)) (v (r+1)) + take (!(x (r+1))) (v (r+1))) +
          take (x (r+1+1)) (v (r+1+1)) := by ac_rfl
      _ = _ := by
        rw [take_complement]
        ac_rfl

theorem chain_interfaces_closed {E : Type*} (v : ℕ → E → ℕ) (x : ℕ → Bool)
    (r : ℕ) (h₀ : x 0 = true) (hr : x (r+1) = false) :
    (∑ i ∈ range (r+1), (take (!(x i)) (v i) + take (x (i+1)) (v (i+1)))) =
      ∑ i ∈ range r, v (i+1) := by
  rw [chain_interfaces, h₀, hr]
  simp [take]

/-- Additive form of the arbitrary-bit switch cancellation. -/
theorem switch_cancellation {I : Type*} [Fintype I]
    (old subdivisions privateDiff : I → ZMod 2)
    (hloc : ∀ i, old i + subdivisions i + privateDiff i = 0)
    (hsub : (∑ i, subdivisions i) = 0) (hold : (∑ i, old i) = 1) :
    (∑ i, privateDiff i) = 1 := by
  classical
  have h : (∑ i, old i) + (∑ i, subdivisions i) + (∑ i, privateDiff i) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp [hloc]
  rw [hold, hsub, add_zero] at h
  calc
    (∑ i, privateDiff i) = (1 + (∑ i, privateDiff i)) - 1 := by abel
    _ = 0 - 1 := by rw [h]
    _ = 1 := by decide

end DLP.IntegralAudit
