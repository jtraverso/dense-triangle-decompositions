module

public import DLP.Complex

@[expose] public section

/-!
# Local counting for the first-order discharging rule

The estimates use intersections inside the whole vertex set.  In particular,
the red-neighbourhood estimate is `d_R(u) + d_R(v) ≤ (1+d₂)n`.
There is no unjustified subtraction of two vertices from this estimate.
-/

open Finset

noncomputable section

namespace DLP

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma card_inter_lower (s t : Finset V) :
    (s.card : ℝ) + t.card - Fintype.card V ≤ ((s ∩ t).card : ℝ) := by
  have hu : (s ∪ t).card ≤ Fintype.card V := Finset.card_le_univ _
  have he := Finset.card_union_add_card_inter s t
  have hu' : ((s ∪ t).card : ℝ) ≤ Fintype.card V := by exact_mod_cast hu
  have he' : ((s ∪ t).card : ℝ) + (s ∩ t).card = (s.card : ℝ) + t.card := by
    exact_mod_cast he
  linarith

lemma card_sdiff_lower (s t : Finset V) :
    (s.card : ℝ) - t.card ≤ ((s \ t).card : ℝ) := by
  have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := s) (s₂ := t))
  have he := Finset.card_sdiff_add_card_inter s t
  have hi' : ((s ∩ t).card : ℝ) ≤ t.card := by exact_mod_cast hi
  have he' : ((s \ t).card : ℝ) + (s ∩ t).card = (s.card : ℝ) := by
    exact_mod_cast he
  linarith

namespace Complex

lemma red_inter_subset_missing (C : Complex V) (φ : Sym2 V → ℝ)
    (hc : C.Covered φ) {u v : V} (hred : φ s(u, v) < 0) :
    C.redNbrs φ u ∩ C.redNbrs φ v ⊆ C.missing u v := by
  intro w hw
  obtain ⟨huw, hvw⟩ := Finset.mem_inter.mp hw
  obtain ⟨hauw, hruw⟩ := (C.mem_redNbrs φ).mp huw
  obtain ⟨havw, hrvw⟩ := (C.mem_redNbrs φ).mp hvw
  apply Finset.mem_sdiff.mpr
  refine ⟨C.mem_common.mpr ⟨hauw, havw⟩, ?_⟩
  intro hwlink
  have hcovered := hc u v w (C.mem_link.mp hwlink)
  linarith

lemma redDegree_add_le (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂) (hc : C.Covered φ)
    {u v : V} (huv : C.graph.Adj u v) (hred : φ s(u, v) < 0) :
    C.redDegree φ u + C.redDegree φ v ≤ (1 + d₂) * C.order := by
  have hi := Finset.card_le_card (C.red_inter_subset_missing φ hc hred)
  have hi' : ((C.redNbrs φ u ∩ C.redNbrs φ v).card : ℝ) ≤
      (C.missing u v).card := by exact_mod_cast hi
  have hlo := card_inter_lower (C.redNbrs φ u) (C.redNbrs φ v)
  have hm := hd.missing u v huv
  dsimp [redDegree, order]
  dsimp [order] at hm
  nlinarith

lemma link_card_lower (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) {u v : V} (huv : C.graph.Adj u v) :
    (1 - 2 * d₁ - d₂) * C.order ≤ ((C.link u v).card : ℝ) := by
  have hi := card_inter_lower (C.nbrs u) (C.nbrs v)
  have he := C.missing_card_add_link u v
  have he' : ((C.missing u v).card : ℝ) + (C.link u v).card =
      (C.common u v).card := by exact_mod_cast he
  have hu := hd.degree u
  have hv := hd.degree v
  have hm := hd.missing u v huv
  dsimp [degree, order] at hu hv hm ⊢
  dsimp [common] at he'
  nlinarith

lemma redLeft_card_lower_raw (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {u v : V} (huv : C.graph.Adj u v) :
    C.redDegree φ u - (d₁ + d₂) * C.order ≤
      ((C.redLeft φ u v).card : ℝ) := by
  have hs : (C.redNbrs φ u ∩ C.nbrs v) \ C.missing u v ⊆
      C.redLeft φ u v := by
    intro w hw
    obtain ⟨hwuv, hnot⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hru, hnv⟩ := Finset.mem_inter.mp hwuv
    have hcommon : w ∈ C.common u v :=
      C.mem_common.mpr ⟨((C.mem_redNbrs φ).mp hru).1, C.mem_nbrs.mp hnv⟩
    have hlink : w ∈ C.link u v := by
      by_contra hn
      exact hnot (Finset.mem_sdiff.mpr ⟨hcommon, hn⟩)
    exact Finset.mem_inter.mpr ⟨hlink, hru⟩
  have hcard := Finset.card_le_card hs
  have hcard' : (((C.redNbrs φ u ∩ C.nbrs v) \ C.missing u v).card : ℝ) ≤
      (C.redLeft φ u v).card := by exact_mod_cast hcard
  have hi := card_inter_lower (C.redNbrs φ u) (C.nbrs v)
  have hs' := card_sdiff_lower (C.redNbrs φ u ∩ C.nbrs v) (C.missing u v)
  have hv := hd.degree v
  have hm := hd.missing u v huv
  dsimp [degree, order] at hv hm
  dsimp [redDegree, order]
  nlinarith

lemma redLeft_card_lower (C : Complex V) (φ : Sym2 V → ℝ)
    {d₁ d₂ : ℝ} (hd : C.Dense d₁ d₂)
    {u v : V} (huv : C.graph.Adj u v) :
    max (C.redDegree φ u - (d₁ + d₂) * C.order) 0 ≤
      ((C.redLeft φ u v).card : ℝ) := by
  exact max_le (C.redLeft_card_lower_raw φ hd huv) (Nat.cast_nonneg _)

lemma redLeft_disjoint (C : Complex V) (φ : Sym2 V → ℝ)
    (hc : C.Covered φ) {u v : V} (hred : φ s(u, v) < 0) :
    Disjoint (C.redLeft φ u v) (C.redLeft φ v u) := by
  apply Finset.disjoint_left.mpr
  intro w hleft hright
  obtain ⟨hl, hru⟩ := Finset.mem_inter.mp hleft
  obtain ⟨_, hrv⟩ := Finset.mem_inter.mp hright
  have hu := ((C.mem_redNbrs φ).mp hru).2
  have hv := ((C.mem_redNbrs φ).mp hrv).2
  have ht := hc u v w (C.mem_link.mp hl)
  linarith

lemma redLeft_union (C : Complex V) (φ : Sym2 V → ℝ) (u v : V) :
    C.redLeft φ u v ∪ C.redLeft φ v u =
      C.link u v ∩ (C.redNbrs φ u ∪ C.redNbrs φ v) := by
  rw [redLeft, redLeft, C.link_comm v u, Finset.inter_union_distrib_left]

lemma link_card_partition (C : Complex V) (φ : Sym2 V → ℝ)
    (hc : C.Covered φ) {u v : V} (hred : φ s(u, v) < 0) :
    (C.redLeft φ u v).card + (C.redLeft φ v u).card +
      (C.blueBoth φ u v).card = (C.link u v).card := by
  have h := Finset.card_sdiff_add_card_inter (C.link u v)
    (C.redNbrs φ u ∪ C.redNbrs φ v)
  rw [← C.redLeft_union φ u v,
    Finset.card_union_of_disjoint (C.redLeft_disjoint φ hc hred)] at h
  simpa only [blueBoth, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

end Complex

end DLP
