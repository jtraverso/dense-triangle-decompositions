module

public import S10MixedCore

@[expose] public section

/-!
# The actual-graph row dichotomy in S10

A row part is charged to a single missing neighbourhood and two actual bad
links. The bad-link bounds are applied only to present root edges. The row
parts, their cardinalities and the resulting density restrictions are all
constructed from the graph; none of their bounds is assumed.
-/

namespace DLP.S10GraphRows

open DLP.S10MixedCore DLP.S11Density
open DLP.S10FractionalCover

/-- The cancellation identity behind the two-link charge. All edge labels
appearing in both triangle bits are the same actual incidences. -/
theorem two_link_boolean_cover : ∀ a b c d e p q r t : Bool,
    Bool.xor (Bool.xor a b) (Bool.xor c d) ≠ Bool.xor p q →
      triangleBit a c e p r t = true ∨ triangleBit b d e q r t = true := by
  decide

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (f : V → V → Bool) (p : V → Bool)

omit [Fintype V] [DecidableRel G.Adj] in
theorem row_bad_links_cover (u v x y : V)
    (hsep : Bool.xor (rowProduct f u v x) (rowProduct f u v y) ≠
      Bool.xor (p u) (p v)) :
    badBit f p u x y = true ∨ badBit f p v x y = true :=
  two_link_boolean_cover (f u x) (f v x) (f u y) (f v y) (f x y)
    (p u) (p v) (p x) (p y) hsep

theorem rowPart_disjoint (u v : V) :
    Disjoint (rowPart G f u v false) (rowPart G f u v true) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hfalse := (mem_rowPart G f u v x false).mp hx
  have htrue := (mem_rowPart G f u v x true).mp hy
  have : (false : Bool) = true := hfalse.2.symm.trans htrue.2
  cases this

theorem rowPart_union [DecidableEq V] (u v : V) :
    rowPart G f u v false ∪ rowPart G f u v true = commonNeighbors G u v := by
  classical
  ext x
  cases hrow : rowProduct f u v x <;> simp [hrow]

theorem rowPart_card_sum (u v : V) :
    (rowPart G f u v false).card + (rowPart G f u v true).card =
      (commonNeighbors G u v).card := by
  classical
  rw [← Finset.card_union_of_disjoint (rowPart_disjoint G f u v), rowPart_union]

theorem rowPart_card_complement (u v : V) (s : Bool) :
    (rowPart G f u v s).card + (rowPart G f u v (!s)).card =
      (commonNeighbors G u v).card := by
  cases s
  · exact rowPart_card_sum G f u v
  · simpa only [Bool.not_true, add_comm] using rowPart_card_sum G f u v

/-- A witness in the appropriate row part covers the entire charged part
using one missing neighbourhood and two actual bad links. -/
theorem rowPart_subset_charge [DecidableEq V] (u v x : V) (s : Bool)
    (hsep : Bool.xor (rowProduct f u v x) s ≠ Bool.xor (p u) (p v)) :
    rowPart G f u v s ⊆
      (closedMissing G x ∪ badNeighbors G f p u x) ∪ badNeighbors G f p v x := by
  classical
  intro y hy
  obtain ⟨⟨huy, hvy⟩, hrowy⟩ := (mem_rowPart G f u v y s).mp hy
  by_cases hxy : G.Adj x y
  · have hsepy : Bool.xor (rowProduct f u v x) (rowProduct f u v y) ≠
        Bool.xor (p u) (p v) := by rw [hrowy]; exact hsep
    rcases row_bad_links_cover f p u v x y hsepy with hu | hv
    · simp [huy, hxy, hu]
    · simp [hvy, hxy, hv]
  · simp [hxy]

theorem rowPart_card_le_of_witness (h : MixedData G f p)
    (u v x : V) (s : Bool) (hx : x ∈ commonNeighbors G u v)
    (hsep : Bool.xor (rowProduct f u v x) s ≠ Bool.xor (p u) (p v)) :
    (rowPart G f u v s).card ≤ 2 * h.M + h.D := by
  classical
  have hcard := Finset.card_le_card (rowPart_subset_charge G f p u v x s hsep)
  have h₁ := Finset.card_union_le (closedMissing G x) (badNeighbors G f p u x)
  have h₂ := Finset.card_union_le
    (closedMissing G x ∪ badNeighbors G f p u x) (badNeighbors G f p v x)
  obtain ⟨hux, hvx⟩ := (mem_commonNeighbors G u v x).mp hx
  have hmiss := h.missing x
  have hbad₁ := h.bad u x hux
  have hbad₂ := h.bad v x hvx
  omega

/-- Equal-parity nonconstant rows have both parts bounded by `2M+D`. -/
theorem rowPart_card_le_of_same_parity_of_not_twin (h : MixedData G f p)
    (u v : V) (hp : p u = p v) (hnt : ¬Twin G f p u v) (s : Bool) :
    (rowPart G f u v s).card ≤ 2 * h.M + h.D := by
  classical
  have hw : ∃ x ∈ commonNeighbors G u v, rowProduct f u v x ≠ s := by
    by_contra hn
    push Not at hn
    exact hnt ⟨hp, s, hn⟩
  obtain ⟨x, hx, hrow⟩ := hw
  apply rowPart_card_le_of_witness G f p h u v x s hx
  rw [← hp, Bool.xor_self]
  cases hprod : rowProduct f u v x <;> cases s <;> simp_all

theorem rowPart_card_le_of_same_parity_of_nonconstant (h : MixedData G f p)
    (u v : V) (hp : p u = p v)
    (hfalse : (rowPart G f u v false).Nonempty)
    (htrue : (rowPart G f u v true).Nonempty) (s : Bool) :
    (rowPart G f u v s).card ≤ 2 * h.M + h.D := by
  apply rowPart_card_le_of_same_parity_of_not_twin G f p h u v hp ?_ s
  rintro ⟨_, t, ht⟩
  obtain ⟨x, hx⟩ := hfalse
  obtain ⟨y, hy⟩ := htrue
  obtain ⟨hxG, hxrow⟩ := (mem_rowPart G f u v x false).mp hx
  obtain ⟨hyG, hyrow⟩ := (mem_rowPart G f u v y true).mp hy
  have hx' := ht x ((mem_commonNeighbors G u v x).mpr hxG)
  have hy' := ht y ((mem_commonNeighbors G u v y).mpr hyG)
  have : (false : Bool) = true := hxrow.symm.trans (hx'.trans (hy'.symm.trans hyrow))
  cases this

/-- Opposite-parity rows have both parts bounded, including empty parts. -/
theorem rowPart_card_le_of_opposite_parity (h : MixedData G f p)
    (u v : V) (hp : p u ≠ p v) (s : Bool) :
    (rowPart G f u v s).card ≤ 2 * h.M + h.D := by
  classical
  by_cases hs : (rowPart G f u v s).Nonempty
  · obtain ⟨x, hx⟩ := hs
    obtain ⟨hxG, hxrow⟩ := (mem_rowPart G f u v x s).mp hx
    apply rowPart_card_le_of_witness G f p h u v x s
      ((mem_commonNeighbors G u v x).mpr hxG)
    rw [hxrow, Bool.xor_self]
    cases hu : p u <;> cases hv : p v <;> simp_all
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [hempty]
    simp

/-- The graph row dichotomy, without any density assumption. -/
theorem nonTwin_rowPart_card_le (h : MixedData G f p)
    (u v : V) (hnt : ¬Twin G f p u v) (s : Bool) :
    (rowPart G f u v s).card ≤ 2 * h.M + h.D := by
  by_cases hp : p u = p v
  · exact rowPart_card_le_of_same_parity_of_not_twin G f p h u v hp hnt s
  · exact rowPart_card_le_of_opposite_parity G f p h u v hp s

theorem row_dichotomy (h : MixedData G f p) (u v : V) :
    Twin G f p u v ∨ ∀ s : Bool, (rowPart G f u v s).card ≤ 2 * h.M + h.D := by
  classical
  by_cases ht : Twin G f p u v
  · exact Or.inl ht
  · exact Or.inr (nonTwin_rowPart_card_le G f p h u v ht)

/-- Under the mixed region, opposite-parity rows cannot have an empty part. -/
theorem opposite_rowPart_nonempty (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (u v : V) (hp : p u ≠ p v) (s : Bool) :
    (rowPart G f u v s).Nonempty := by
  by_contra hn
  have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
  have hsum := rowPart_card_complement G f u v s
  have hother := rowPart_card_le_of_opposite_parity G f p h u v hp (!s)
  have hlower := commonNeighbors_card_lower G h u v
  rw [hempty, Finset.card_empty, zero_add] at hsum
  omega

/-- One opposite-parity pair already forces the mixed density bound. -/
theorem n_le_four_mul_D_add_M (h : MixedData G f p)
    (u v : V) (hp : p u ≠ p v) :
    Fintype.card V ≤ 4 * (h.D + h.M) := by
  have hfalse := rowPart_card_le_of_opposite_parity G f p h u v hp false
  have htrue := rowPart_card_le_of_opposite_parity G f p h u v hp true
  have hsum := rowPart_card_sum G f u v
  have hlower := commonNeighbors_card_lower G h u v
  omega

theorem twelve_D_lt_order (h : MixedData G f p)
    (hregion : 3 * h.M + 6 * h.D < Fintype.card V)
    (u v : V) (hp : p u ≠ p v) :
    12 * h.D < Fintype.card V := by
  have hs := n_le_four_mul_D_add_M G f p h u v hp
  omega

end DLP.S10GraphRows
