module

public import DLP.SteinerUpper.WeightedChain
public import RequestProject.TypedTriangle.Packing

@[expose] public section

namespace DLP.R10
open Finset TypedTriangle LatinonEntropy

noncomputable section
open Classical

variable {V A : Type*} [Fintype V]

abbrev HostDecomposition (H : Host V A) (types : Set (Multiset A)) :=
  {P : Finset (Finset V) // IsDecomposition H types (edges H) P}

def edgeOwner {H : Host V A} {types : Set (Multiset A)}
    (P : HostDecomposition H types) (e : Sym2 V) : Finset V :=
  if he : e ∈ edges H then Classical.choose (P.property.exists_mem he) else ∅

private theorem edgeOwner_spec {H : Host V A} {types : Set (Multiset A)}
    (P : HostDecomposition H types) {e : Sym2 V} (he : e ∈ edges H) :
    edgeOwner P e ∈ P.val ∧ e ∈ triEdges (edgeOwner P e) := by
  simpa only [edgeOwner,dite_eq_left he] using Classical.choose_spec (P.property.exists_mem he)

private theorem edgeOwner_eq {H : Host V A} {types : Set (Multiset A)}
    (P : HostDecomposition H types) {e : Sym2 V} {T : Finset V} (hT : T ∈ P.val)
    (he : e ∈ triEdges T) : edgeOwner P e = T := by
  have hs := edgeOwner_spec P (P.property.subset hT he)
  exact P.property.unique hs.1 hT hs.2 he

/-- The decomposition is revealed at the first edge of each of its
faces. These coordinates are the actual edges of the host. -/
def firstOwnerEdge {H : Host V A} {types : Set (Multiset A)}
    (P : HostDecomposition H types) (key : Sym2 V → ℕ) (e : Sym2 V) : Prop :=
  ∀ g ∈ triEdges (edgeOwner P e), key e ≤ key g

/-- The edges required to remain unrevealed for an alternative face
through `e`. -/
def requiredOwnerEdges {H : Host V A} {types : Set (Multiset A)}
    (P : HostDecomposition H types) (e : Sym2 V) (T : Finset V) : Finset (Sym2 V) :=
  ((triEdges T).erase e).biUnion (fun f => triEdges (edgeOwner P f))

/-- Every alternative triangle has two distinct other owners, each
with three edges outside the owner of the active coordinate. -/
theorem alternative_owner_edges {H : Host V A} {types : Set (Multiset A)}
    (P : HostDecomposition H types) {e : Sym2 V} {T : Finset V}
    (hT : IsAllowed H types T) (he : e ∈ triEdges T) (hne : T ≠ edgeOwner P e) :
    (requiredOwnerEdges P e T).card = 6 ∧ requiredOwnerEdges P e T ⊆ edges H ∧
      Disjoint (requiredOwnerEdges P e T) (triEdges (edgeOwner P e)) := by
  let E := (triEdges T).erase e
  have hs {f : Sym2 V} (hf : f ∈ triEdges T) := edgeOwner_spec P (triEdges_subset_edges hT hf)
  have hc {f : Sym2 V} (hf : f ∈ triEdges T) : (edgeOwner P f).card = 3 :=
    (P.property.1 _ (hs hf).1).1
  have howners {a b : Sym2 V} (ha : a ∈ triEdges T) (hb : b ∈ triEdges T) (h : a ≠ b) :
      edgeOwner P a ≠ edgeOwner P b := by
    intro hab
    have hT' := eq_of_two_edges hT.1 (hc ha) h ha hb (hs ha).2
      (hab.symm ▸ (hs hb).2)
    exact hne (hT'.trans (edgeOwner_eq P (hs ha).1 (hT' ▸ he)).symm)
  have hpd : (E : Set (Sym2 V)).PairwiseDisjoint (fun f => triEdges (edgeOwner P f)) := by
    intro a ha b hb hne
    have ha' := mem_of_mem_erase ha
    have hb' := mem_of_mem_erase hb
    exact P.property.2.1 (hs ha').1 (hs hb').1 (howners ha' hb' hne)
  refine ⟨?_,?_,?_⟩
  · change (E.biUnion (fun f => triEdges (edgeOwner P f))).card = 6
    rw [card_biUnion hpd, sum_congr rfl (fun f hf => card_triEdges_three (hc (mem_of_mem_erase hf)))]
    simp [card_erase_of_mem he,card_triEdges_three hT.1]
  · intro f hf
    obtain ⟨g,hg,hf⟩ := mem_biUnion.mp hf
    exact P.property.subset (hs (mem_of_mem_erase hg)).1 hf
  · apply Finset.disjoint_left.mpr
    intro f hf hfe
    obtain ⟨g,hg,hf⟩ := mem_biUnion.mp hf
    obtain ⟨hge,hgT⟩ := mem_erase.mp hg
    exact Finset.disjoint_left.mp (P.property.2.1 (hs hgT).1 (hs he).1 (howners hgT he hge)) hf hfe

def candidatesAt {H : Host V A} {types : Set (Multiset A)}
    (P : HostDecomposition H types) (key : Sym2 V → ℕ) (e : Sym2 V) : Finset (Finset V) :=
  univ.filter fun T => IsAllowed H types T ∧ e ∈ triEdges T ∧
    ∀ f ∈ (triEdges T).erase e, ∀ g ∈ triEdges (edgeOwner P f), key e ≤ key g

/-- Every permitted triangle in the decomposition contributes its
reference score at exactly one revealed edge. -/
theorem host_active_reference_score {H : Host V A} {types : Set (Multiset A)}
    (P : HostDecomposition H types) (key : Sym2 V → ℕ) (hkey : Set.InjOn key (edges H))
    (w : Finset V → ℝ) :
    (∑ e ∈ edges H, if firstOwnerEdge P key e then Real.log (w (edgeOwner P e)) else 0) =
      ∑ T ∈ P.val, Real.log (w T) := by
  rw [← sum_filter]
  apply sum_bij (fun e _ => edgeOwner P e)
  · intro e he
    exact (edgeOwner_spec P (mem_filter.mp he).1).1
  · intro e he f hf heq
    obtain ⟨he,hae⟩ := mem_filter.mp he
    obtain ⟨hf,haf⟩ := mem_filter.mp hf
    apply hkey he hf
    have h₁ := (edgeOwner_spec P hf).2
    have h₂ := (edgeOwner_spec P he).2
    rw [← heq] at h₁
    rw [heq] at h₂
    exact le_antisymm (hae f h₁) (haf e h₂)
  · intro T hT
    have hne : (triEdges T).Nonempty := by
      apply card_pos.mp
      rw [card_triEdges_three (P.property.1 T hT).1]
      decide
    obtain ⟨e,he,hmin⟩ := (triEdges T).exists_min_image key hne
    have heq := edgeOwner_eq P hT he
    refine ⟨e,mem_filter.mpr ⟨P.property.subset hT he,?_⟩,heq⟩
    simpa only [firstOwnerEdge,heq] using hmin
  · intro e _
    rfl

set_option maxHeartbeats 1600000 in
/-- The weighted exposure bound for an arbitrary allowed-face host.
The entropy chain uses only physical host edges and only permitted
triangles in each candidate sum. -/
theorem host_weighted_reveal_bound (H : Host V A) (types : Set (Multiset A))
    (S : Finset (HostDecomposition H types)) (hS : S.Nonempty)
    (key : Sym2 V → ℕ) (hkey : Set.InjOn key (edges H))
    (w : Finset V → ℝ) (hw : ∀ T, 0 ≤ w T)
    (hwpos : ∀ P ∈ S, ∀ T ∈ P.val, 0 < w T) :
    (S.card : ℝ) * Real.log S.card ≤ ∑ P ∈ S, ∑ e ∈ edges H,
      if firstOwnerEdge P key e then
        Real.log (∑ T ∈ candidatesAt P key e, w T) - Real.log (w (edgeOwner P e))
      else 0 := by
  let f (e : Sym2 V) (P : HostDecomposition H types) := edgeOwner P e
  have hdet (P Q : HostDecomposition H types) (h : ∀ e ∈ edges H, f e P = f e Q) : P = Q := by
    have hsub (U Z : HostDecomposition H types) (hu : ∀ e ∈ edges H, f e U = f e Z) : U.val ⊆ Z.val := by
      intro T hT
      have hc : 0 < (triEdges T).card := by rw [card_triEdges_three (U.property.1 T hT).1]; decide
      obtain ⟨e,he⟩ := card_pos.mp hc
      have heH := U.property.subset hT he
      have hT' : T = f e Z := (edgeOwner_eq U hT he).symm.trans (hu e heH)
      exact hT'.symm ▸ (edgeOwner_spec Z heH).1
    exact Subtype.ext (Subset.antisymm (hsub P Q h) (hsub Q P (fun e he => (h e he).symm)))
  have hchain := weighted_chain_bound key f (fun _ => (1 : ℝ)) (fun _ => w) (edges H) S hkey
    (fun P _ Q _ h => hdet P Q h) hS (fun _ _ => zero_lt_one)
    (fun e he P hP => hwpos P hP _ (edgeOwner_spec P he).1)
  simp only [weightedFamilyEntropy,sum_const,nsmul_eq_mul,mul_one,Real.log_one,one_mul,mul_zero,sub_zero] at hchain
  refine hchain.trans (sum_le_sum fun P hP => sum_le_sum fun e he => ?_)
  have hself : f e P ∈ (revealFibre S (edges H) key f e P).image (f e) :=
    mem_image.mpr ⟨P,by simp [revealFibre,hP],rfl⟩
  have ha : 0 < availableReference S (edges H) key f (fun _ => w) e P :=
    (hwpos P hP _ (edgeOwner_spec P he).1).trans_le (single_le_sum (fun T _ => hw T) hself)
  by_cases hactive : firstOwnerEdge P key e
  · rw [ite_eq_left hactive]
    apply sub_le_sub_right (Real.log_le_log ha ?_)
    apply sum_le_sum_of_subset_of_nonneg _ (fun T _ _ => hw T)
    intro T hT
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hT
    simp only [revealFibre,mem_filter] at hQ
    have hag := hQ.2
    have heQ := edgeOwner_spec Q he
    refine mem_filter.mpr ⟨mem_univ _,Q.property.1 _ heQ.1,heQ.2,?_⟩
    intro a ha g hg
    by_contra! h
    have haQ := mem_of_mem_erase ha
    have hPowner := edgeOwner_spec P (Q.property.subset heQ.1 haQ)
    have hgH := P.property.subset hPowner.1 hg
    have hPg : f g P = f a P := edgeOwner_eq P hPowner.1 hg
    have hQg : f g Q = f a P := (hag g hgH h).trans hPg
    have hgQ := edgeOwner_spec Q hgH
    have haQ' : a ∈ triEdges (f g Q) := hQg.symm ▸ hPowner.2
    have heq : f g Q = f e Q := Q.property.unique hgQ.1 heQ.1 haQ' haQ
    have heP : e ∈ triEdges (f a P) := hQg ▸ (heq.symm ▸ heQ.2)
    have heq' : f e P = f a P := edgeOwner_eq P hPowner.1 heP
    have hg' : g ∈ triEdges (f e P) := heq'.symm ▸ hg
    exact (not_lt_of_ge (hactive g hg')) h
  · rw [ite_eq_right hactive]
    unfold firstOwnerEdge at hactive
    push Not at hactive
    obtain ⟨g,hg,hge⟩ := hactive
    have hPe := edgeOwner_spec P he
    have hgH := P.property.subset hPe.1 hg
    have hPg : f g P = f e P := edgeOwner_eq P hPe.1 hg
    have hs : (revealFibre S (edges H) key f e P).image (f e) = {f e P} := by
      ext T
      constructor
      · intro hT
        obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hT
        simp only [revealFibre,mem_filter] at hQ
        have heq : f g Q = f e P := (hQ.2 g hgH hge).trans hPg
        have heq' : f e Q = f g Q := edgeOwner_eq Q (edgeOwner_spec Q hgH).1 (heq.symm ▸ hPe.2)
        exact mem_singleton.mpr (heq'.trans heq)
      · intro hT
        rwa [mem_singleton.mp hT]
    simp only [availableReference,hs,sum_singleton,sub_self,le_refl]

end
end DLP.R10

#print axioms DLP.R10.host_weighted_reveal_bound
#print axioms DLP.R10.alternative_owner_edges
#print axioms DLP.R10.host_active_reference_score
