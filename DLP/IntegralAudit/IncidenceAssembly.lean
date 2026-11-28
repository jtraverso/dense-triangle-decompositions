module

public import DLP.ComplexIncidence

@[expose] public section

/-! R16 candidate: exact incidence bookkeeping for R14's ordinary catalogue,
private gadgets, parity bank and lattice-compatible residual.  All sums use
natural multiplicities until the explicit integer-lattice step.  This file
must be elaborated and kernel-checked before being called formalized. -/

namespace DLP.IntegralAudit
open Finset
noncomputable section

variable {E T I : Type*} [Fintype T]

/-- Natural physical load of a multiset encoded by multiplicities. -/
def load (c : E → T → ℕ) (w : T → ℕ) : E → ℕ :=
  fun e => ∑ t, w t * c e t

def intLoad (c : E → T → ℕ) (w : T → ℤ) : E → ℤ :=
  fun e => ∑ t, w t * (c e t : ℤ)

def Compatible (c : E → T → ℕ) (f : E → ℤ) : Prop :=
  ∃ w : T → ℤ, intLoad c w = f

def castVec (f : E → ℕ) : E → ℤ := fun e => f e

@[simp] theorem load_zero (c : E → T → ℕ) : load c 0 = 0 := by
  funext e
  simp [load]

theorem load_add (c : E → T → ℕ) (u v : T → ℕ) :
    load c (u + v) = load c u + load c v := by
  funext e
  simp [load, add_mul, Finset.sum_add_distrib]

theorem load_sum (c : E → T → ℕ) (S : Finset I) (w : I → T → ℕ) :
    load c (∑ i ∈ S, w i) = ∑ i ∈ S, load c (w i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp [hi, load_add, ih]

theorem intLoad_sub (c : E → T → ℕ) (u v : T → ℤ) :
    intLoad c (u - v) = intLoad c u - intLoad c v := by
  funext e
  simp [intLoad, sub_mul, Finset.sum_sub_distrib]

theorem intLoad_cast (c : E → T → ℕ) (u : T → ℕ) :
    intLoad c (castVec u) = castVec (load c u) := by
  funext e
  simp [intLoad, castVec, load, Nat.cast_sum, Nat.cast_mul]

theorem compatible_load (c : E → T → ℕ) (u : T → ℕ) :
    Compatible c (castVec (load c u)) :=
  ⟨castVec u, intLoad_cast c u⟩

theorem compatible_sub (c : E → T → ℕ) {f g : E → ℤ}
    (hf : Compatible c f) (hg : Compatible c g) : Compatible c (f - g) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  exact ⟨u - v, by rw [intLoad_sub, hu, hv]⟩

/-- Selection acts on actual edge loads, not abstract colour profiles. -/
def take (s : Bool) (v : E → ℕ) : E → ℕ := if s then v else 0

theorem take_complement (s : Bool) (v : E → ℕ) :
    take s v + take (!s) v = v := by
  cases s <;> simp [take]

/-- A single catalogue entry.  OFF covers the private edges; ON covers them,
the ordinary root, and a partner terminal (zero for a single absorber). -/
structure Mode (c : E → T → ℕ) (priv root terminal : E → ℕ) where
  off : T → ℕ
  on : T → ℕ
  off_load : load c off = priv
  on_load : load c on = priv + root + terminal

def Mode.choose {c : E → T → ℕ} {p r u : E → ℕ}
    (M : Mode c p r u) (s : Bool) : T → ℕ := if s then M.on else M.off

theorem Mode.choose_load {c : E → T → ℕ} {p r u : E → ℕ}
    (M : Mode c p r u) (s : Bool) :
    load c (M.choose s) = p + take s r + take s u := by
  cases s <;> simp [Mode.choose, take, M.off_load, M.on_load]

variable [Fintype I]

theorem catalogue_load (c : E → T → ℕ) (p r u : I → E → ℕ)
    (M : ∀ i, Mode c (p i) (r i) (u i)) (s : I → Bool) :
    load c (∑ i, (M i).choose (s i)) =
      (∑ i, p i) + (∑ i, take (s i) (r i)) + (∑ i, take (s i) (u i)) := by
  classical
  rw [load_sum]
  calc
    _ = ∑ i, (p i + take (s i) (r i) + take (s i) (u i)) :=
      Finset.sum_congr rfl (fun i _ => (M i).choose_load (s i))
    _ = _ := by simp only [Finset.sum_add_distrib]

theorem terminals_split (s : I → Bool) (u : I → E → ℕ) :
    (∑ i, take (s i) (u i)) + (∑ i, take (!(s i)) (u i)) = ∑ i, u i := by
  classical
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => take_complement (s i) (u i))

/-- Global catalogue identity.  Different unused root modes may overlap.
Only the selected ordinary roots must partition the prescribed demand.
The bank may cover an extra permanently-unselected terminal by including
its load in `bankBase`. -/
theorem catalogue_complete (c : E → T → ℕ) (p r u : I → E → ℕ)
    (M : ∀ i, Mode c (p i) (r i) (u i)) (s : I → Bool)
    (demand bankBase : E → ℕ) (bank : T → ℕ)
    (hroots : (∑ i, take (s i) (r i)) = demand)
    (hbank : load c bank = bankBase + (∑ i, take (!(s i)) (u i))) :
    ∃ w : T → ℕ, load c w = demand + (∑ i, p i) + (∑ i, u i) + bankBase := by
  classical
  refine ⟨(∑ i, (M i).choose (s i)) + bank, ?_⟩
  rw [load_add, catalogue_load, hroots, hbank]
  calc
    _ = demand + (∑ i, p i) +
        ((∑ i, take (s i) (u i)) + (∑ i, take (!(s i)) (u i))) + bankBase := by ac_rfl
    _ = _ := by rw [terminals_split]

/-- Unit physical edge loads prevent repeated copies of a permitted face. -/
theorem multiplicity_le_one (c : E → T → ℕ) (w : T → ℕ)
    (hnonempty : ∀ t, ∃ e, c e t = 1) (hload : ∀ e, load c w e ≤ 1) :
    ∀ t, w t ≤ 1 := by
  classical
  intro t
  obtain ⟨e, he⟩ := hnonempty t
  have hh : w t * c e t ≤ ∑ q, w q * c e q :=
    Finset.single_le_sum (fun q _ => Nat.zero_le (w q * c e q)) (Finset.mem_univ t)
  rw [he, mul_one] at hh
  exact hh.trans (hload e)

/-- The lattice subtraction required after the greedy pre and cover-down.
The residual is a NATURAL vector; subtraction is only in the integer lattice. -/
theorem residual_compatible (c : E → T → ℕ) (full residual : E → ℕ)
    (pre cover basal : T → ℕ)
    (hfull : Compatible c (castVec full))
    (hledger : full = load c pre + load c cover + load c basal + residual) :
    Compatible c (castVec residual) := by
  have h₁ := compatible_sub c hfull (compatible_load c pre)
  have h₂ := compatible_sub c h₁ (compatible_load c cover)
  have h₃ := compatible_sub c h₂ (compatible_load c basal)
  have he : castVec full - castVec (load c pre) - castVec (load c cover) -
      castVec (load c basal) = castVec residual := by
    funext e
    have hh := congrFun hledger e
    simp only [Pi.add_apply] at hh
    have hc := congrArg (fun z : ℕ => (z : ℤ)) hh
    simp only [Nat.cast_add] at hc
    simp only [Pi.sub_apply, castVec]
    omega
  rw [he] at h₃
  exact h₃

/-- Conditional existence assembly.  This is not the dense theorem: the
geometric hypotheses must be discharged by the preceding absorber lemmas. -/
theorem complete_from_compatible_residual (c : E → T → ℕ) (full residual : E → ℕ)
    (pre cover basal : T → ℕ) (hfull : Compatible c (castVec full))
    (hledger : full = load c pre + load c cover + load c basal + residual)
    (habsorb : Compatible c (castVec residual) →
      ∃ w : T → ℕ, load c w = load c basal + residual) :
    ∃ w : T → ℕ, load c w = full := by
  obtain ⟨w, hw⟩ := habsorb (residual_compatible c full residual pre cover basal hfull hledger)
  refine ⟨pre + cover + w, ?_⟩
  rw [load_add, load_add, hw, hledger]
  ac_rfl

/-- The finite incidence model is exactly the prescribed faces of DLP.Complex.
The duplicated directed-edge rows impose the same physical constraints. -/
def coeff {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)
    (e : ComplexIncidence.Edge C) (t : ComplexIncidence.Face C) : ℕ := by
  classical
  exact if ComplexIncidence.incidence C e t then 1 else 0

theorem coeff_nonempty {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V) :
    ∀ t, ∃ e, coeff C e t = 1 := by
  classical
  intro t
  obtain ⟨e, he⟩ := ComplexIncidence.column_nonempty C t
  exact ⟨e, by simp [coeff, he]⟩

/-- A natural solution of the actual DLP incidence equations is a 0/1 solution. -/
theorem physical_multiplicity {V : Type*} [Fintype V] [DecidableEq V] (C : Complex V)
    (w : ComplexIncidence.Face C → ℕ) (hw : load (coeff C) w = 1) :
    ∀ t, w t ≤ 1 := by
  apply multiplicity_le_one (coeff C) w (coeff_nonempty C)
  intro e
  rw [hw]
  simp

end
end DLP.IntegralAudit
