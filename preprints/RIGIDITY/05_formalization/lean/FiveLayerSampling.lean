import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DLP.PaperC.FiveLayers

open Finset
open scoped Classical BigOperators

noncomputable section

/-- Completing the missing matching after restricting to two
five-vertex selections preserves every original missing edge. -/
theorem extend_five_layer_matching {t : ℕ} (μ : Equiv.Perm (Fin t))
    (X Y : Fin 5 ↪ Fin t) :
    ∃ p : Equiv.Perm (Fin 5), ∀ x y, μ (X x) = Y y → p x = y := by
  let R := (univ : Finset (Fin 5)).image Y
  let f (x : Fin 5) := μ (X x)
  let S : Set (Fin 5) := {x | f x ∈ R}
  have hcard : Fintype.card (Fin 5) = R.card := by
    simp [R,card_image_of_injective _ Y.injective]
  have hmap : S.MapsTo f R := fun _ h => h
  have hinj : S.InjOn f := (μ.injective.comp X.injective).injOn
  obtain ⟨g,hg⟩ := hmap.exists_equiv_extend_of_card_eq hcard hinj
  let e : Fin 5 ≃ ↥R := Equiv.ofBijective
    (fun y => ⟨Y y,mem_image_of_mem Y (mem_univ y)⟩)
    ⟨fun a b h => Y.injective (congrArg Subtype.val h),
      fun y => by
        obtain ⟨a,_,ha⟩ := mem_image.mp y.property
        exact ⟨a,Subtype.ext ha⟩⟩
  refine ⟨g.trans e.symm,?_⟩
  intro x y h
  apply e.injective
  rw [Equiv.trans_apply,e.apply_symm_apply]
  apply Subtype.ext
  have hx : x ∈ S := by
    change μ (X x) ∈ R
    rw [h]
    exact mem_image_of_mem Y (mem_univ y)
  exact (hg x hx).trans h

/-- Any two present edges in a pair of roles are related by relabelings
that preserve the missing matching in that pair. -/
theorem missing_matching_edge_transport {t : ℕ} (μ : Equiv.Perm (Fin t))
    {x y x' y' : Fin t} (hxy : μ x ≠ y) (hxy' : μ x' ≠ y') :
    ∃ g h : Equiv.Perm (Fin t), g x = x' ∧ h y = y' ∧ ∀ v, h (μ v) = μ (g v) := by
  let a := μ.symm y
  let a' := μ.symm y'
  have ha : x ≠ a := fun h => hxy (by simpa [a] using congrArg μ h)
  have ha' : x' ≠ a' := fun h => hxy' (by simpa [a'] using congrArg μ h)
  let e := Equiv.swap x x'
  have hex : e x = x' := Equiv.swap_apply_left _ _
  have hne : x' ≠ e a := hex ▸ e.injective.ne ha
  let f := Equiv.swap (e a) a'
  let g := e.trans f
  let h := (μ.symm.trans g).trans μ
  refine ⟨g,h,?_,?_,?_⟩
  · change f (e x) = x'
    rw [hex]
    exact Equiv.swap_apply_of_ne_of_ne hne ha'
  · change μ (f (e a)) = y'
    rw [Equiv.swap_apply_left]
    exact μ.apply_symm_apply y'
  · intro v
    change μ (g (μ.symm (μ v))) = μ (g v)
    rw [μ.symm_apply_apply]

private theorem exists_embedding_covering {t : ℕ} (ht : 5 ≤ t)
    (S : Finset (Fin t)) (hS : S.card ≤ 5) :
    ∃ X : Fin 5 ↪ Fin t, ∀ x ∈ S, ∃ i, X i = x := by
  obtain ⟨T,hST,_,hT⟩ := exists_subsuperset_card_eq
    (show S ⊆ univ from subset_univ _) hS (by simpa using ht)
  let e := (T.equivFinOfCardEq hT).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),?_⟩
  intro x hx
  refine ⟨e.symm ⟨x,hST hx⟩,?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hST hx⟩)

/-- The perfect matchings extending the ambient missing edges in one sampled pair. -/
abbrev Ext {t : ℕ} (μ : Equiv.Perm (Fin t)) (X Y : Fin 5 ↪ Fin t) :=
  {p : Equiv.Perm (Fin 5) // ∀ i j, μ (X i) = Y j → p i = j}

instance {t : ℕ} (μ : Equiv.Perm (Fin t)) (X Y : Fin 5 ↪ Fin t) : Fintype (Ext μ X Y) :=
  Fintype.ofFinite _

instance {t : ℕ} (μ : Equiv.Perm (Fin t)) (X Y : Fin 5 ↪ Fin t) : Nonempty (Ext μ X Y) := by
  obtain ⟨p,hp⟩ := extend_five_layer_matching μ X Y
  exact ⟨⟨p,hp⟩⟩

/-- Coordinated relabelings preserve all extension choices in a sampled pair. -/
def extTransport {t : ℕ} (μ : Equiv.Perm (Fin t)) (X Y : Fin 5 ↪ Fin t)
    (g h : Equiv.Perm (Fin t)) (he : ∀ x, h (μ x) = μ (g x)) :
    Ext μ X Y ≃ Ext μ (X.trans g.toEmbedding) (Y.trans h.toEmbedding) where
  toFun p := ⟨p.val,fun i j hij => p.property i j (by
    apply h.injective
    rw [he]
    exact hij)⟩
  invFun p := ⟨p.val,fun i j hij => p.property i j (by
    change μ (g (X i)) = h (Y j)
    rw [← he,hij])⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every permissible ambient triple survives some sampled layer.
For its three edges, the selected roles contain the missing partners of
the first endpoints. This protects the triple under every completion. -/
theorem exists_five_layer_containing_triple {t : ℕ} (ht : 5 ≤ t)
    (p q r : Equiv.Perm (Fin t)) {x y z : Fin t}
    (hxy : p x ≠ y) (hxz : q x ≠ z) (hyz : r y ≠ z) :
    ∃ (X Y Z : Fin 5 ↪ Fin t) (i j k : Fin 5),
      X i = x ∧ Y j = y ∧ Z k = z ∧
      (∀ f : Ext p X Y, f.val i ≠ j) ∧
      (∀ f : Ext q X Z, f.val i ≠ k) ∧
      (∀ f : Ext r Y Z, f.val j ≠ k) := by
  obtain ⟨X,hX⟩ := exists_embedding_covering ht {x} (by simp)
  obtain ⟨Y,hY⟩ := exists_embedding_covering ht {y,p x}
    ((card_insert_le _ _).trans (by simp))
  obtain ⟨Z,hZ⟩ := exists_embedding_covering ht {z,q x,r y}
    ((card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) 1).trans (by simp)))
  obtain ⟨i,hi⟩ := hX x (by simp)
  obtain ⟨j,hj⟩ := hY y (by simp)
  obtain ⟨j',hj'⟩ := hY (p x) (by simp)
  obtain ⟨k,hk⟩ := hZ z (by simp)
  obtain ⟨k',hk'⟩ := hZ (q x) (by simp)
  obtain ⟨k'',hk''⟩ := hZ (r y) (by simp)
  refine ⟨X,Y,Z,i,j,k,hi,hj,hk,?_,?_,?_⟩
  · intro f hf
    have hjj := (f.property i j' (by rw [hi,hj'])).symm.trans hf
    exact hxy (hj'.symm.trans ((congrArg Y hjj).trans hj))
  · intro f hf
    have hkk := (f.property i k' (by rw [hi,hk'])).symm.trans hf
    exact hxz (hk'.symm.trans ((congrArg Z hkk).trans hk))
  · intro f hf
    have hkk := (f.property j k'' (by rw [hj,hk''])).symm.trans hf
    exact hyz (hk''.symm.trans ((congrArg Z hkk).trans hk))

#print axioms exists_five_layer_containing_triple

/-- Unit incidence of one ambient edge in a completed sampled pair. -/
def pairPresence {t : ℕ} {μ : Equiv.Perm (Fin t)} {X Y : Fin 5 ↪ Fin t}
    (p : Ext μ X Y) (e : Fin t × Fin t) : ℝ :=
  ∑ a : Fin 5 × Fin 5, if (X a.1,Y a.2) = e ∧ p.val a.1 ≠ a.2 then 1 else 0

def pairDensity {t : ℕ} (μ : Equiv.Perm (Fin t)) (e : Fin t × Fin t) : ℝ :=
  𝔼 X : Fin 5 ↪ Fin t, 𝔼 Y : Fin 5 ↪ Fin t, 𝔼 p : Ext μ X Y, pairPresence p e

private theorem pairPresence_sum {t : ℕ} {μ : Equiv.Perm (Fin t)} {X Y : Fin 5 ↪ Fin t}
    (p : Ext μ X Y) :
    ∑ e : Fin t × Fin t, pairPresence p e = 20 := by
  unfold pairPresence
  rw [sum_comm]
  have hinner (a : Fin 5 × Fin 5) :
      (∑ e : Fin t × Fin t, if (X a.1,Y a.2) = e ∧ p.val a.1 ≠ a.2 then (1 : ℝ) else 0) =
        if p.val a.1 ≠ a.2 then 1 else 0 := by
    by_cases h : p.val a.1 ≠ a.2
    · simp [h,eq_comm (a := (X a.1,Y a.2))]
    · simp [h]
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  have hrow (a : Fin 5) : (∑ b : Fin 5, if p.val a ≠ b then (1 : ℝ) else 0) = 4 := by
    have h (b : Fin 5) : (if p.val a ≠ b then (1 : ℝ) else 0) =
        1 - (if b = p.val a then 1 else 0) := by
      by_cases hb : b = p.val a <;> simp [hb,Ne.symm]
    simp_rw [h,sum_sub_distrib]
    norm_num
  simp_rw [hrow]
  norm_num

theorem pairDensity_sum {t : ℕ} (ht : 5 ≤ t) (μ : Equiv.Perm (Fin t)) :
    ∑ e, pairDensity μ e = 20 := by
  let _ : Nonempty (Fin 5 ↪ Fin t) := ⟨Fin.castLEEmb ht⟩
  unfold pairDensity
  simp_rw [← expect_sum_comm,pairPresence_sum,Fintype.expect_const]

theorem pairDensity_missing {t : ℕ} (μ : Equiv.Perm (Fin t)) (x : Fin t) :
    pairDensity μ (x,μ x) = 0 := by
  have hf (X Y : Fin 5 ↪ Fin t) (p : Ext μ X Y) : pairPresence p (x,μ x) = 0 := by
    apply sum_eq_zero
    intro a _
    apply ite_eq_right
    rintro ⟨he,hn⟩
    apply hn
    exact p.property _ _ (by rw [show X a.1 = x from congrArg Prod.fst he,
      show Y a.2 = μ x from congrArg Prod.snd he])
  simp [pairDensity,hf]

theorem pairDensity_eq {t : ℕ} (μ : Equiv.Perm (Fin t))
    {x y x' y' : Fin t} (hxy : μ x ≠ y) (hxy' : μ x' ≠ y') :
    pairDensity μ (x,y) = pairDensity μ (x',y') := by
  obtain ⟨g,h,hg,hh,he⟩ := missing_matching_edge_transport μ hxy hxy'
  unfold pairDensity
  refine Fintype.expect_equiv (Equiv.embeddingCongr (Equiv.refl _) g) _ _ (fun X => ?_)
  refine Fintype.expect_equiv (Equiv.embeddingCongr (Equiv.refl _) h) _ _ (fun Y => ?_)
  refine Fintype.expect_equiv (extTransport μ X Y g h he) _ _ (fun p => ?_)
  unfold pairPresence
  apply sum_congr rfl
  intro a _
  have hmem : (X a.1,Y a.2) = (x,y) ↔ (g (X a.1),h (Y a.2)) = (x',y') := by
    rw [← hg,← hh,Prod.mk.injEq,Prod.mk.injEq,g.injective.eq_iff,h.injective.eq_iff]
  change (if (X a.1,Y a.2) = (x,y) ∧ p.val a.1 ≠ a.2 then (1 : ℝ) else 0) =
    if (g (X a.1),h (Y a.2)) = (x',y') ∧ p.val a.1 ≠ a.2 then 1 else 0
  simp only [hmem]

/-- Uniform sampling assigns the same mass to each ambient edge. Since every
sampled pair retains twenty edges, this determines the common mass exactly. -/
theorem pairDensity_of_present {t : ℕ} (ht : 5 ≤ t) (μ : Equiv.Perm (Fin t))
    {x y : Fin t} (hxy : μ x ≠ y) :
    pairDensity μ (x,y) = 20 / ((t : ℝ)*((t : ℝ)-1)) := by
  let a := pairDensity μ (x,y)
  have hrow (u : Fin t) : (∑ v : Fin t, pairDensity μ (u,v)) = ((t : ℝ)-1)*a := by
    have he (v : Fin t) : pairDensity μ (u,v) = a - (if v = μ u then a else 0) := by
      by_cases h : v = μ u
      · subst v
        rw [pairDensity_missing,ite_eq_left rfl,sub_self]
      · rw [ite_eq_right h,sub_zero]
        exact pairDensity_eq μ (Ne.symm h) hxy
    simp_rw [he,sum_sub_distrib]
    simp [sub_mul]
  have hs := pairDensity_sum ht μ
  rw [Fintype.sum_prod_type] at hs
  simp_rw [hrow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have ht' : (5 : ℝ) ≤ t := by exact_mod_cast ht
  apply (eq_div_iff (mul_ne_zero (show (t : ℝ) ≠ 0 by linarith)
    (show (t : ℝ)-1 ≠ 0 by linarith))).mpr
  change a * ((t : ℝ)*((t : ℝ)-1)) = 20
  linarith only [show a*((t : ℝ)*((t : ℝ)-1)) =
    (t : ℝ)*(((t : ℝ)-1)*a) by ring, hs]

#print axioms pairDensity_sum
#print axioms pairDensity_eq
#print axioms pairDensity_of_present

end
end DLP.PaperC.FiveLayers
