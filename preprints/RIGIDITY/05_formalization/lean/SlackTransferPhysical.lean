module

public import SlackTransferRepair
public import DLP.Trades
public import RequestProject.TypedTriangle.Packing

@[expose] public section

open Finset TypedTriangle DLP.Round11
open scoped Classical BigOperators

noncomputable section

namespace DLP.PaperC.SlackTransfer

variable {V : Type*}

def repairFaces (F : Finset (Sym2 V)) (u v z : Sym2 V → V) : Finset (Finset V) :=
  F.biUnion fun e => {{u e, v e, z e}}

/-- The selected apices give a physical packing of the exceptional roots
and their chosen common sides. -/
theorem isDecomposition_repairFaces {I : Type*} (H : Host V I)
    (types : Set (Multiset I)) (J F : Finset (Sym2 V)) (hJF : Disjoint J F)
    (u v z : Sym2 V → V) (candidate : Sym2 V → Finset V) {T : ℕ}
    (h : CappedRepair F u v candidate T z)
    (hlabel : ∀ e ∈ F, s(u e, v e) = e) (hne : ∀ e ∈ F, u e ≠ v e)
    (hcand : ∀ e ∈ F, ∀ w ∈ candidate e, w ≠ u e ∧ w ≠ v e ∧
      reserveSides (u e) (v e) w ⊆ J ∧ IsAllowed H types ({u e, v e, w} : Finset V)) :
    IsDecomposition H types (F ∪ usedSides F u v z) (repairFaces F u v z) := by
  let sides (e : Sym2 V) := reserveSides (u e) (v e) (z e)
  let piece (e : Sym2 V) := {e} ∪ sides e
  have hside (e : Sym2 V) (he : e ∈ F) : sides e ⊆ J :=
    (hcand e he (z e) (h.eligible e he)).2.2.1
  have hlocal (e : Sym2 V) (he : e ∈ F) :
      IsDecomposition H types (piece e) {{u e, v e, z e}} := by
    obtain ⟨hzu, hzv, _, hallowed⟩ := hcand e he (z e) (h.eligible e he)
    refine ⟨?_, by simp, ?_⟩
    · intro U hU
      obtain rfl := mem_singleton.mp hU
      exact hallowed
    · rw [singleton_biUnion, DLP.Trades.triEdges_triple (hne e he) hzu.symm hzv.symm]
      ext a
      simp only [piece, sides, reserveSides, hlabel e he, mem_union, mem_insert, mem_singleton]
  have hpieces : (F : Set (Sym2 V)).PairwiseDisjoint piece := by
    intro e he f hf hef
    change Disjoint ({e} ∪ sides e) ({f} ∪ sides f)
    have cross (e f : Sym2 V) (he : e ∈ F) (hf : f ∈ F) :
        Disjoint ({e} : Finset (Sym2 V)) (sides f) :=
      hJF.symm.mono (singleton_subset_iff.mpr he) (hside f hf)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨by simpa using hef, cross e f he hf⟩,
      disjoint_union_right.mpr ⟨(cross f e hf he).symm, h.disjointSides he hf hef⟩⟩
  have hcover : F.biUnion piece = F ∪ usedSides F u v z := by
    unfold piece
    rw [biUnion_union, biUnion_singleton_eq_self]
    rfl
  rw [← hcover]
  exact isDecomposition_biUnion F piece _ hlocal hpieces

/-- Removing the repair leaves the common skeleton minus the used sides. -/
theorem repair_residual_edges (J F : Finset (Sym2 V)) (hJF : Disjoint J F)
    (u v z : Sym2 V → V) :
    (J ∪ F) \ (F ∪ usedSides F u v z) = J \ usedSides F u v z := by
  ext e
  by_cases heF : e ∈ F
  · have heJ : e ∉ J := fun he => disjoint_left.mp hJF he heF
    simp [heF, heJ]
  · simp [heF]

def residualCharge (J F : Finset (Sym2 V)) (u v z : Sym2 V → V)
    (weight : Sym2 V → ZMod 4) : ZMod 4 :=
  ∑ e ∈ J \ usedSides F u v z, weight e

/-- Changing only the last apex changes the residual character by the
negative of the change in the charge of its two common edges. -/
theorem residualCharge_sub (J F : Finset (Sym2 V)) (u v z₀ z₁ : Sym2 V → V)
    (weight : Sym2 V → ZMod 4) {f : Sym2 V} (hf : f ∈ F) (hne : u f ≠ v f)
    (hfixed : ∀ e, e ≠ f → z₀ e = z₁ e)
    (hsub₀ : usedSides F u v z₀ ⊆ J) (hsub₁ : usedSides F u v z₁ ⊆ J)
    (hdis₀ : (F : Set (Sym2 V)).PairwiseDisjoint
      (fun e => reserveSides (u e) (v e) (z₀ e)))
    (hdis₁ : (F : Set (Sym2 V)).PairwiseDisjoint
      (fun e => reserveSides (u e) (v e) (z₁ e))) :
    residualCharge J F u v z₀ weight - residualCharge J F u v z₁ weight =
      (weight s(u f, z₁ f) + weight s(v f, z₁ f)) -
        (weight s(u f, z₀ f) + weight s(v f, z₀ f)) := by
  let q (z : Sym2 V → V) (e : Sym2 V) := ∑ a ∈ reserveSides (u e) (v e) (z e), weight a
  have hsum (z : Sym2 V → V) (hsub : usedSides F u v z ⊆ J)
      (hdis : (F : Set (Sym2 V)).PairwiseDisjoint
        (fun e => reserveSides (u e) (v e) (z e))) :
      residualCharge J F u v z weight = (∑ e ∈ J, weight e) - ∑ e ∈ F, q z e := by
    apply eq_sub_iff_add_eq.mpr
    unfold residualCharge
    rw [← sum_biUnion hdis]
    exact sum_sdiff hsub
  have hcommon : ∑ e ∈ F.erase f, q z₀ e = ∑ e ∈ F.erase f, q z₁ e := by
    apply sum_congr rfl
    intro e he
    simp only [q, hfixed e (mem_erase.mp he).1]
  rw [hsum z₀ hsub₀ hdis₀, hsum z₁ hsub₁ hdis₁,
    ← sum_erase_add F (q z₀) hf, ← sum_erase_add F (q z₁) hf, hcommon]
  have hone (w : V) : s(u f, w) ≠ s(v f, w) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨he, _⟩ | ⟨huw, hwv⟩
    · exact hne he
    · exact hne (huw.trans hwv)
  have hpair (z : Sym2 V → V) :
      q z f = weight s(u f, z f) + weight s(v f, z f) := by
    simp [q, reserveSides, hone]
  rw [← hpair z₀, ← hpair z₁]
  abel

/-- The opposite last charges ensure one zero residual character as soon
as the ordinary-lattice parity is available. -/
theorem zero_residualCharge_of_two (x y : ZMod 4) (hx : x = 0 ∨ x = 2)
    (hdiff : x - y = 2) : x = 0 ∨ y = 0 := by
  rcases hx with hx | hx
  · exact Or.inl hx
  · rw [hx, sub_eq_self] at hdiff
    exact Or.inr hdiff

/-- A distinguished root with opposite charges supplies a capped repair
whose residual character vanishes. -/
theorem capped_repair_zero_residual [Fintype V] [Nonempty V]
    (J F : Finset (Sym2 V)) (u v : Sym2 V → V) (candidate : Sym2 V → Finset V)
    {D T K : ℕ} (hT : 0 < T) (hlabel : ∀ e ∈ F, s(u e, v e) = e)
    (hdeg : ∀ a, (incident F a).card ≤ D) (hbudget : F.card / T + 2 * D + 4 * T < K)
    (hcand : ∀ e ∈ F, K ≤ (candidate e).card)
    (hside : ∀ e ∈ F, ∀ w ∈ candidate e, reserveSides (u e) (v e) w ⊆ J)
    {f : Sym2 V} (hf : f ∈ F) (hne : u f ≠ v f) (weight : Sym2 V → ZMod 4)
    (r₀ r₁ : ZMod 4) (hr : r₁ - r₀ = 2)
    (h₀ : K ≤ ((candidate f).filter (fun w => weight s(u f, w) + weight s(v f, w) = r₀)).card)
    (h₁ : K ≤ ((candidate f).filter (fun w => weight s(u f, w) + weight s(v f, w) = r₁)).card)
    (heven : ∀ z, CappedRepair F u v candidate T z →
      residualCharge J F u v z weight = 0 ∨ residualCharge J F u v z weight = 2) :
    ∃ z, CappedRepair F u v candidate T z ∧ residualCharge J F u v z weight = 0 := by
  obtain ⟨z₀, z₁, hz₀, hz₁, hfixed, hc₀, hc₁⟩ := capped_repairs_with_two_charges
    F u v candidate hT hlabel hdeg hbudget hcand hf
    (fun w => weight s(u f, w) + weight s(v f, w)) r₀ r₁ h₀ h₁
  have hsub (z : Sym2 V → V) (hz : CappedRepair F u v candidate T z) :
      usedSides F u v z ⊆ J := by
    intro a ha
    obtain ⟨e, he, ham⟩ := mem_biUnion.mp ha
    exact hside e he (z e) (hz.eligible e he) ham
  have hd := residualCharge_sub J F u v z₀ z₁ weight hf hne hfixed
    (hsub z₀ hz₀) (hsub z₁ hz₁) hz₀.disjointSides hz₁.disjointSides
  change weight s(u f, z₀ f) + weight s(v f, z₀ f) = r₀ at hc₀
  change weight s(u f, z₁ f) + weight s(v f, z₁ f) = r₁ at hc₁
  rw [hc₀, hc₁, hr] at hd
  rcases zero_residualCharge_of_two _ _ (heven _ hz₀) hd with hzero | hzero
  · exact ⟨z₀, hz₀, hzero⟩
  · exact ⟨z₁, hz₁, hzero⟩

#print axioms isDecomposition_repairFaces
#print axioms repair_residual_edges
#print axioms residualCharge_sub
#print axioms capped_repair_zero_residual

end DLP.PaperC.SlackTransfer
