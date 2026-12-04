module

public import S10MixedCover
public import S10Twins

@[expose] public section

/-!
# Switching normalization on an incomplete host

The switching sign of an arbitrary vertex is obtained from an actual
neighbour in the large parity-one class. Twin-sign composition proves
consistency of these choices; the oriented equation on parity-one edges
then makes every actual edge incident to that class positive.

The concrete endpoint derives its twin and orientation inputs from the
mixed-host fractional-cover theorem, not from a completed sign matrix.
-/

namespace DLP.S10MixedNormalization

open DLP.S10MixedCore DLP.S10Twins DLP.S10MixedCover DLP.S10MaximalClique
open DLP.S10FractionalCover

variable {V : Type*}

theorem switched_badBit (f : V → V → Bool) (g p : V → Bool) (u v w : V) :
    badBit (switched f g) p u v w = badBit f p u v w := by
  unfold badBit triangleBit switched
  rw [sign_triangle_switch_identity]

theorem switched_rowProduct (f : V → V → Bool) (g : V → Bool) (u v x : V) :
    rowProduct (switched f g) u v x =
      Bool.xor (Bool.xor (g u) (g v)) (rowProduct f u v x) := by
  unfold rowProduct switched
  cases g u <;> cases g v <;> cases g x <;>
    cases f u x <;> cases f v x <;> rfl

variable [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (f : V → V → Bool) (p : V → Bool)

omit [DecidableEq V] in
theorem switched_badNeighbors (g : V → Bool) (u v : V) :
    badNeighbors G (switched f g) p u v = badNeighbors G f p u v := by
  ext x
  simp only [mem_badNeighbors, switched_badBit]

omit [DecidableEq V] in
/-- Switching preserves the concrete codegree and missing-degree budgets. -/
def switchMixedData (h : MixedData G f p) (g : V → Bool) :
    MixedData G (switched f g) p where
  D := h.D
  M := h.M
  symmetric := switched_symmetric f g h.symmetric
  diagonal := switched_diagonal f g h.diagonal
  missing := h.missing
  bad := by
    intro u v huv
    rw [switched_badNeighbors]
    exact h.bad u v huv

omit [DecidableEq V] in
/-- The common-neighbour twin relation is invariant under switching. -/
theorem switched_twin_iff (g : V → Bool) (u v : V) :
    Twin G (switched f g) p u v ↔ Twin G f p u v := by
  constructor
  · rintro ⟨hp, s, hs⟩
    refine ⟨hp, Bool.xor (Bool.xor (g u) (g v)) s, ?_⟩
    intro x hx
    have hh := hs x hx
    rw [switched_rowProduct] at hh
    have hinv : ∀ a b c : Bool, Bool.xor a b = c → b = Bool.xor a c := by decide
    exact hinv _ _ _ hh
  · rintro ⟨hp, s, hs⟩
    refine ⟨hp, Bool.xor (Bool.xor (g u) (g v)) s, ?_⟩
    intro x hx
    rw [switched_rowProduct, hs x hx]

/-- Construct a global switch from actual twin signs, using only neighbours
in the large parity-one class to extend the switch to every vertex. -/
theorem exists_normalizing_switch_of_twin_class
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hlarge : 2 * h.D < (Finset.univ.filter fun x => p x = true).card)
    (htwins : ∀ u v, p u = true → p v = true → Twin G f p u v)
    (horient : ∀ u v, G.Adj u v → p u = true → p v = true →
      ∀ x ∈ commonNeighbors G u v, rowProduct f u v x = f u v) :
    ∃ g : V → Bool,
      (∀ u v, p u = true → G.Adj u v → switched f g u v = false) ∧
      (∀ u v w, badBit (switched f g) p u v w = badBit f p u v w) := by
  classical
  let A := {u : V // p u = true}
  have hpos : 0 < (Finset.univ.filter fun x => p x = true).card := by omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hpos
  have hpa₀ : p a₀ = true := (Finset.mem_filter.mp ha₀).2
  let root : A := ⟨a₀, hpa₀⟩
  have htw (u v : A) : Twin G f p u.val v.val := htwins u.val v.val u.property v.property
  choose s hs using (fun u : A => (htw root u).2)
  have hpair (u v : A) : ∀ x ∈ commonNeighbors G u.val v.val,
      rowProduct f u.val v.val x = Bool.xor (s u) (s v) := by
    apply twin_sign_compose G f p h hregion (htw u root) (htw root v) (s u) (s v) ?_ (hs v)
    intro x hx
    have hx' : x ∈ commonNeighbors G root.val u.val := by
      simpa only [mem_commonNeighbors, and_comm] using hx
    simpa only [rowProduct, Bool.xor_comm] using hs u x hx'
  have hex (x : V) : ∃ a : A, G.Adj a.val x := by
    obtain ⟨a, hpa, hxa, _⟩ := minority_common_neighbor G f p h hlarge x x
    exact ⟨⟨a, hpa⟩, hxa.symm⟩
  choose anchor hanchor using hex
  let g : V → Bool := fun x => Bool.xor (s (anchor x)) (f (anchor x).val x)
  have hagree (u : A) : g u.val = s u := by
    obtain ⟨x, hx⟩ := commonThree_nonempty G h (by omega) (anchor u.val).val u.val u.val
    obtain ⟨hax, hux, _⟩ := (mem_commonThree G (anchor u.val).val u.val u.val x).mp hx
    have hx' : x ∈ commonNeighbors G (anchor u.val).val u.val :=
      (mem_commonNeighbors G _ _ x).mpr ⟨hax, hux⟩
    have hsuv := hpair (anchor u.val) u x hx'
    have ho := horient (anchor u.val).val u.val (hanchor u.val)
      (anchor u.val).property u.property x hx'
    have heq : f (anchor u.val).val u.val = Bool.xor (s (anchor u.val)) (s u) :=
      ho.symm.trans hsuv
    dsimp only [g]
    rw [heq]
    simp
  refine ⟨g, ?_, switched_badBit f g p⟩
  intro u v hpu huv
  let uA : A := ⟨u, hpu⟩
  have hv : v ∈ commonNeighbors G u (anchor v).val :=
    (mem_commonNeighbors G _ _ v).mpr ⟨huv, hanchor v⟩
  have hsign := hpair uA (anchor v) v hv
  have hgu := hagree uA
  change Bool.xor (Bool.xor (g u) (f u v)) (g v) = false
  rw [hgu]
  dsimp only [g]
  have hid : ∀ a b c d : Bool, Bool.xor b d = Bool.xor a c →
      Bool.xor (Bool.xor a b) (Bool.xor c d) = false := by decide
  exact hid _ _ _ _ hsign

/-- Concrete S10 normalization: fractional-cover rigidity supplies all
minority twins and their oriented edge equations before the switch is built. -/
theorem exists_normalizing_switch
    (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (hminority : (Finset.univ.filter fun x => p x = true).card ≤ h.M + 2 * h.D)
    (hlarge : 2 * h.D < (Finset.univ.filter fun x => p x = true).card) :
    ∃ g : V → Bool,
      (∀ u v, p u = true → G.Adj u v → switched f g u v = false) ∧
      (∀ u v w, badBit (switched f g) p u v w = badBit f p u v w) := by
  exact exists_normalizing_switch_of_twin_class G f p h hregion hlarge
    (minority_one_twin_class G f p h hregion hminority hlarge)
    (minority_edge_rowProduct_eq G f p h hregion hminority)

end DLP.S10MixedNormalization
