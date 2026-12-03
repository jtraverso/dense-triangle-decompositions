module

public import S10GraphRows

/-!
# Twin equivalence and composition of its signs

The common-neighbour signs of two successive twin pairs compose on their
common triple neighbourhood. A non-twin row part is too small to contain
that neighbourhood in the S10 region, which proves transitivity.
-/

@[expose] public section

namespace DLP.S10Twins

open DLP.S10MixedCore

variable {V : Type*}

theorem rowProduct_compose (f : V → V → Bool) (u v w x : V) :
    Bool.xor (rowProduct f u v x) (rowProduct f v w x) = rowProduct f u w x := by
  unfold rowProduct
  cases f u x <;> cases f v x <;> cases f w x <;> rfl

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (f : V → V → Bool) (p : V → Bool)

theorem twin_refl (u : V) : Twin G f p u u := by
  refine ⟨rfl, false, ?_⟩
  intro x _
  simp [rowProduct]

theorem twin_symm {u v : V} (h : Twin G f p u v) : Twin G f p v u := by
  obtain ⟨hp, s, hs⟩ := h
  refine ⟨hp.symm, s, ?_⟩
  intro x hx
  have hx' : x ∈ commonNeighbors G u v := by
    simpa only [mem_commonNeighbors, and_comm] using hx
  simpa only [rowProduct, Bool.xor_comm] using hs x hx'

theorem twin_trans_of_part_bound
    (h : MixedData G f p)
    (hparts : ∀ u v, ¬Twin G f p u v → ∀ s,
      (rowPart G f u v s).card ≤ 2 * h.M + h.D)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    {u v w : V} (huv : Twin G f p u v) (hvw : Twin G f p v w) :
    Twin G f p u w := by
  classical
  by_contra hnt
  obtain ⟨_, s, hs⟩ := huv
  obtain ⟨_, t, ht⟩ := hvw
  have hsub : commonThree G u v w ⊆ rowPart G f u w (Bool.xor s t) := by
    intro x hx
    obtain ⟨hu, hv, hw⟩ := (mem_commonThree G u v w x).mp hx
    apply (mem_rowPart G f u w x (Bool.xor s t)).mpr
    refine ⟨⟨hu, hw⟩, ?_⟩
    rw [← rowProduct_compose f u v w x]
    rw [hs x ((mem_commonNeighbors G u v x).mpr ⟨hu, hv⟩),
      ht x ((mem_commonNeighbors G v w x).mpr ⟨hv, hw⟩)]
  have hcard := Finset.card_le_card hsub
  have hpart := hparts u w hnt (Bool.xor s t)
  have hcommon := commonThree_card_lower G h u v w
  omega

/-- The constant signs compose on the whole common neighbourhood, not only
on the common triple neighbourhood used to prove transitivity. -/
theorem twin_sign_compose_of_part_bound
    (h : MixedData G f p)
    (hparts : ∀ u v, ¬Twin G f p u v → ∀ s,
      (rowPart G f u v s).card ≤ 2 * h.M + h.D)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    {u v w : V} (huv : Twin G f p u v) (hvw : Twin G f p v w)
    (s t : Bool)
    (hs : ∀ x ∈ commonNeighbors G u v, rowProduct f u v x = s)
    (ht : ∀ x ∈ commonNeighbors G v w, rowProduct f v w x = t) :
    ∀ x ∈ commonNeighbors G u w, rowProduct f u w x = Bool.xor s t := by
  obtain ⟨_, r, hr⟩ := twin_trans_of_part_bound G f p h hparts hregion huv hvw
  obtain ⟨x, hx⟩ := commonThree_nonempty G h (by omega) u v w
  obtain ⟨hu, hv, hw⟩ := (mem_commonThree G u v w x).mp hx
  have heq : r = Bool.xor s t := by
    rw [← hr x ((mem_commonNeighbors G u w x).mpr ⟨hu, hw⟩),
      ← rowProduct_compose f u v w x,
      hs x ((mem_commonNeighbors G u v x).mpr ⟨hu, hv⟩),
      ht x ((mem_commonNeighbors G v w x).mpr ⟨hv, hw⟩)]
  intro y hy
  exact (hr y hy).trans heq

/-- Twin transitivity derived from the original mixed-host data and region. -/
theorem twin_trans
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    {u v w : V} (huv : Twin G f p u v) (hvw : Twin G f p v w) :
    Twin G f p u w :=
  twin_trans_of_part_bound G f p h
    (DLP.S10GraphRows.nonTwin_rowPart_card_le G f p h) hregion huv hvw

/-- Sign composition derived from actual graph bounds, without a supplied
transitivity assumption or a separately postulated correlation estimate. -/
theorem twin_sign_compose
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    {u v w : V} (huv : Twin G f p u v) (hvw : Twin G f p v w)
    (s t : Bool)
    (hs : ∀ x ∈ commonNeighbors G u v, rowProduct f u v x = s)
    (ht : ∀ x ∈ commonNeighbors G v w, rowProduct f v w x = t) :
    ∀ x ∈ commonNeighbors G u w, rowProduct f u w x = Bool.xor s t :=
  twin_sign_compose_of_part_bound G f p h
    (DLP.S10GraphRows.nonTwin_rowPart_card_le G f p h) hregion huv hvw s t hs ht

theorem twin_equivalence
    (h : MixedData G f p) (hregion : 3 * h.M + 6 * h.D < Fintype.card V) :
    Equivalence (Twin G f p) :=
  ⟨twin_refl G f p, fun hxy => twin_symm G f p hxy,
    fun hxy hyz => twin_trans G f p h hregion hxy hyz⟩

end DLP.S10Twins
