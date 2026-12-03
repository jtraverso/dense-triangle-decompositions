import FiveLayerSampling
import FiveLayerWeights

namespace DLP.PaperC.FiveLayers

open Finset
open scoped Classical BigOperators

noncomputable section

private def pushWeight {t : ℕ} (X Y Z : Fin 5 ↪ Fin t)
    (w : Fin 5 → Fin 5 → Fin 5 → ℝ) (x y z : Fin t) : ℝ :=
  ∑ i, ∑ j, ∑ k, if X i = x ∧ Y j = y ∧ Z k = z then w i j k else 0

private theorem pushWeight_sum_last {t : ℕ} (X Y Z : Fin 5 ↪ Fin t)
    (w : Fin 5 → Fin 5 → Fin 5 → ℝ) (x y : Fin t) :
    (∑ z, pushWeight X Y Z w x y z) =
      ∑ i, ∑ j, if X i = x ∧ Y j = y then ∑ k, w i j k else 0 := by
  unfold pushWeight
  simp_rw [sum_comm (s := (univ : Finset (Fin t))) (t := (univ : Finset (Fin 5)))]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : X i = x ∧ Y j = y
  · have hh (k : Fin 5) :
        (∑ z : Fin t, if X i = x ∧ Y j = y ∧ Z k = z then w i j k else 0) = w i j k := by
      simp [h.1,h.2,eq_comm (a := Z k)]
    simp [hh,h]
  · have hh (k : Fin 5) (z : Fin t) : ¬ (X i = x ∧ Y j = y ∧ Z k = z) :=
      fun hz => h ⟨hz.1,hz.2.1⟩
    simp only [hh,ite_false,sum_const_zero,h]

private theorem pushWeight_swap_last {t : ℕ} (X Y Z : Fin 5 ↪ Fin t)
    (w : Fin 5 → Fin 5 → Fin 5 → ℝ) (x y z : Fin t) :
    pushWeight X Y Z w x y z = pushWeight X Z Y (fun i k j => w i j k) x z y := by
  unfold pushWeight
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  simp only [and_comm (a := Y j = y) (b := Z k = z)]

private theorem pushWeight_swap_first {t : ℕ} (X Y Z : Fin 5 ↪ Fin t)
    (w : Fin 5 → Fin 5 → Fin 5 → ℝ) (x y z : Fin t) :
    pushWeight X Y Z w x y z = pushWeight Y X Z (fun j i k => w i j k) y x z := by
  unfold pushWeight
  rw [sum_comm]
  simp only [and_left_comm]

private theorem pushWeight_pair_load {t : ℕ} {μ : Equiv.Perm (Fin t)}
    {X Y : Fin 5 ↪ Fin t} (Z : Fin 5 ↪ Fin t) (p : Ext μ X Y)
    (w : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (hload : ∀ i j, (∑ k, w i j k) = if p.val i ≠ j then 1 else 0)
    (x y : Fin t) :
    (∑ z, pushWeight X Y Z w x y z) = pairPresence p (x,y) := by
  rw [pushWeight_sum_last,pairPresence,Fintype.sum_prod_type]
  simp_rw [hload,Prod.mk.injEq]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : X i = x ∧ Y j = y <;> simp [h]

private def localWeight {t : ℕ} {μ ν ξ : Equiv.Perm (Fin t)} {X Y Z : Fin 5 ↪ Fin t}
    (p : Ext μ X Y) (q : Ext ν X Z) (r : Ext ξ Y Z) :=
  (five_layer_weights p.val q.val r.val).choose

private theorem localWeight_loads {t : ℕ} {μ ν ξ : Equiv.Perm (Fin t)}
    {X Y Z : Fin 5 ↪ Fin t} (p : Ext μ X Y) (q : Ext ν X Z) (r : Ext ξ Y Z) :
    (∀ i j, ∑ k, localWeight p q r i j k = if p.val i ≠ j then 1 else 0) ∧
    (∀ i k, ∑ j, localWeight p q r i j k = if q.val i ≠ k then 1 else 0) ∧
    (∀ j k, ∑ i, localWeight p q r i j k = if r.val j ≠ k then 1 else 0) := by
  obtain ⟨_,_,hzero,hxy,hxz,hyz⟩ := (five_layer_weights p.val q.val r.val).choose_spec
  refine ⟨?_,?_,?_⟩
  · intro i j
    split_ifs with h
    · exact hxy i j h
    · exact sum_eq_zero (fun k _ => hzero i j k (fun ha => h ha.1))
  · intro i k
    split_ifs with h
    · exact hxz i k h
    · exact sum_eq_zero (fun j _ => hzero i j k (fun ha => h ha.2.1))
  · intro j k
    split_ifs with h
    · exact hyz j k h
    · exact sum_eq_zero (fun i _ => hzero i j k (fun ha => h ha.2.2))

private def meanWeight {t : ℕ} (μ ν ξ : Equiv.Perm (Fin t)) (x y z : Fin t) : ℝ :=
  𝔼 X : Fin 5 ↪ Fin t, 𝔼 Y : Fin 5 ↪ Fin t, 𝔼 Z : Fin 5 ↪ Fin t,
  𝔼 p : Ext μ X Y, 𝔼 q : Ext ν X Z, 𝔼 r : Ext ξ Y Z,
    pushWeight X Y Z (localWeight p q r) x y z

theorem meanWeight_xy {t : ℕ} (ht : 5 ≤ t) (μ ν ξ : Equiv.Perm (Fin t)) (x y : Fin t) :
    (∑ z, meanWeight μ ν ξ x y z) = pairDensity μ (x,y) := by
  let _ : Nonempty (Fin 5 ↪ Fin t) := ⟨Fin.castLEEmb ht⟩
  have h (X Y Z : Fin 5 ↪ Fin t) (p : Ext μ X Y) (q : Ext ν X Z) (r : Ext ξ Y Z) :
      (∑ z, pushWeight X Y Z (localWeight p q r) x y z) = pairPresence p (x,y) :=
    pushWeight_pair_load Z p _ (localWeight_loads p q r).1 x y
  unfold meanWeight pairDensity
  simp_rw [← expect_sum_comm,h,Fintype.expect_const]

theorem meanWeight_xz {t : ℕ} (ht : 5 ≤ t) (μ ν ξ : Equiv.Perm (Fin t)) (x z : Fin t) :
    (∑ y, meanWeight μ ν ξ x y z) = pairDensity ν (x,z) := by
  let _ : Nonempty (Fin 5 ↪ Fin t) := ⟨Fin.castLEEmb ht⟩
  have h (X Y Z : Fin 5 ↪ Fin t) (p : Ext μ X Y) (q : Ext ν X Z) (r : Ext ξ Y Z) :
      (∑ y, pushWeight X Y Z (localWeight p q r) x y z) = pairPresence q (x,z) := by
    simp_rw [pushWeight_swap_last X Y Z (localWeight p q r)]
    exact pushWeight_pair_load Y q _ (localWeight_loads p q r).2.1 x z
  unfold meanWeight pairDensity
  simp_rw [← expect_sum_comm,h,Fintype.expect_const]

theorem meanWeight_yz {t : ℕ} (ht : 5 ≤ t) (μ ν ξ : Equiv.Perm (Fin t)) (y z : Fin t) :
    (∑ x, meanWeight μ ν ξ x y z) = pairDensity ξ (y,z) := by
  let _ : Nonempty (Fin 5 ↪ Fin t) := ⟨Fin.castLEEmb ht⟩
  have h (X Y Z : Fin 5 ↪ Fin t) (p : Ext μ X Y) (q : Ext ν X Z) (r : Ext ξ Y Z) :
      (∑ x, pushWeight X Y Z (localWeight p q r) x y z) = pairPresence r (y,z) := by
    simp_rw [pushWeight_swap_first X Y Z (localWeight p q r)]
    simp_rw [pushWeight_swap_last Y X Z (fun j i k => localWeight p q r i j k)]
    exact pushWeight_pair_load X r _ (localWeight_loads p q r).2.2 y z
  unfold meanWeight pairDensity
  simp_rw [← expect_sum_comm,h,Fintype.expect_const]

private theorem real_expect_nonneg {A : Type} [Fintype A] {f : A → ℝ}
    (hf : ∀ a, 0 ≤ f a) : 0 ≤ 𝔼 a, f a := by
  unfold Finset.expect
  rw [NNRat.smul_def]
  exact mul_nonneg (by positivity) (sum_nonneg fun a _ => hf a)

private theorem real_expect_pos {A : Type} [Fintype A] {f : A → ℝ}
    (hf : ∀ a, 0 ≤ f a) (a : A) (ha : 0 < f a) : 0 < 𝔼 a, f a := by
  let _ : Nonempty A := ⟨a⟩
  unfold Finset.expect
  rw [NNRat.smul_def]
  exact mul_pos (by positivity) (sum_pos' (fun i _ => hf i) ⟨a,mem_univ _,ha⟩)

private theorem pushed_localWeight_nonneg {t : ℕ} {μ ν ξ : Equiv.Perm (Fin t)}
    {X Y Z : Fin 5 ↪ Fin t} (p : Ext μ X Y) (q : Ext ν X Z) (r : Ext ξ Y Z)
    (x y z : Fin t) : 0 ≤ pushWeight X Y Z (localWeight p q r) x y z := by
  unfold pushWeight
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => ?_
  split_ifs
  · exact ((five_layer_weights p.val q.val r.val).choose_spec.1 i j k).1
  · exact le_rfl

theorem meanWeight_nonneg {t : ℕ} (μ ν ξ : Equiv.Perm (Fin t)) (x y z : Fin t) :
    0 ≤ meanWeight μ ν ξ x y z := by
  unfold meanWeight
  repeat (apply real_expect_nonneg; intro)
  exact pushed_localWeight_nonneg _ _ _ _ _ _

theorem meanWeight_pos {t : ℕ} (ht : 5 ≤ t) (μ ν ξ : Equiv.Perm (Fin t))
    {x y z : Fin t} (hxy : μ x ≠ y) (hxz : ν x ≠ z) (hyz : ξ y ≠ z) :
    0 < meanWeight μ ν ξ x y z := by
  obtain ⟨X,Y,Z,i,j,k,hi,hj,hk,hp,hq,hr⟩ :=
    exists_five_layer_containing_triple ht μ ν ξ hxy hxz hyz
  let p := Classical.choice (inferInstance : Nonempty (Ext μ X Y))
  let q := Classical.choice (inferInstance : Nonempty (Ext ν X Z))
  let r := Classical.choice (inferInstance : Nonempty (Ext ξ Y Z))
  have hpos : 0 < pushWeight X Y Z (localWeight p q r) x y z := by
    unfold pushWeight
    refine sum_pos' ?_ ⟨i,mem_univ _,sum_pos' ?_ ⟨j,mem_univ _,sum_pos' ?_ ⟨k,mem_univ _,?_⟩⟩⟩
    · intro a _
      refine sum_nonneg fun b _ => sum_nonneg fun c _ => ?_
      split_ifs
      · exact ((five_layer_weights p.val q.val r.val).choose_spec.1 a b c).1
      · exact le_rfl
    · intro b _
      refine sum_nonneg fun c _ => ?_
      split_ifs
      · exact ((five_layer_weights p.val q.val r.val).choose_spec.1 i b c).1
      · exact le_rfl
    · intro c _
      split_ifs
      · exact ((five_layer_weights p.val q.val r.val).choose_spec.1 i j c).1
      · exact le_rfl
    · rw [ite_eq_left ⟨hi,hj,hk⟩]
      exact (by norm_num : (0 : ℝ) < 1/7).trans_le
        ((five_layer_weights p.val q.val r.val).choose_spec.2.1 i j k ⟨hp p,hq q,hr r⟩)
  unfold meanWeight
  refine real_expect_pos (fun _ => ?_) X (real_expect_pos (fun _ => ?_) Y
    (real_expect_pos (fun _ => ?_) Z (real_expect_pos (fun _ => ?_) p
      (real_expect_pos (fun _ => ?_) q (real_expect_pos (fun _ => ?_) r hpos)))))
  all_goals
    repeat (apply real_expect_nonneg; intro)
    exact pushed_localWeight_nonneg _ _ _ _ _ _

theorem meanWeight_zero {t : ℕ} (μ ν ξ : Equiv.Perm (Fin t)) {x y z : Fin t}
    (hn : ¬ (μ x ≠ y ∧ ν x ≠ z ∧ ξ y ≠ z)) :
    meanWeight μ ν ξ x y z = 0 := by
  have hw (X Y Z : Fin 5 ↪ Fin t) (p : Ext μ X Y) (q : Ext ν X Z) (r : Ext ξ Y Z) :
      pushWeight X Y Z (localWeight p q r) x y z = 0 := by
    unfold pushWeight
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
    split_ifs with h
    · obtain ⟨hi,hj,hk⟩ := h
      apply (five_layer_weights p.val q.val r.val).choose_spec.2.2.1
      intro ha
      apply hn
      exact ⟨fun h => ha.1 (p.property i j (by rwa [hi,hj])),
        fun h => ha.2.1 (q.property i k (by rwa [hi,hk])),
        fun h => ha.2.2 (r.property j k (by rwa [hj,hk]))⟩
    · rfl
  simp [meanWeight,hw]

private def scaledMeanWeight {t : ℕ} (μ ν ξ : Equiv.Perm (Fin t)) (x y z : Fin t) : ℝ :=
  meanWeight μ ν ξ x y z / (20 / ((t : ℝ)*((t : ℝ)-1)))

set_option maxHeartbeats 1200000 in
/-- Positive local weights, uniformly over the missing matchings at any
fixed layer size at least five. -/
theorem layer_weights (t : ℕ) (ht : 5 ≤ t) :
    ∃ a : ℝ, 0 < a ∧ ∀ μ ν ξ : Equiv.Perm (Fin t),
      ∃ w : Fin t → Fin t → Fin t → ℝ,
        (∀ x y z, ¬ (μ x ≠ y ∧ ν x ≠ z ∧ ξ y ≠ z) → w x y z = 0) ∧
        (∀ x y z, μ x ≠ y ∧ ν x ≠ z ∧ ξ y ≠ z → a ≤ w x y z ∧ w x y z ≤ 1) ∧
        (∀ x y, μ x ≠ y → ∑ z, w x y z = 1) ∧
        (∀ x z, ν x ≠ z → ∑ y, w x y z = 1) ∧
        (∀ y z, ξ y ≠ z → ∑ x, w x y z = 1) := by
  let P := Equiv.Perm (Fin t)
  let I := P × P × P × Fin t × Fin t × Fin t
  let f (i : I) := scaledMeanWeight i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
  let S := insert (1 : ℝ) ((univ.image f).filter fun v => 0 < v)
  have hS : S.Nonempty := ⟨1,mem_insert_self _ _⟩
  let a := S.min' hS
  have ha : 0 < S.min' hS := by
    have hmem := min'_mem S hS
    rcases mem_insert.mp hmem with h | h
    · rw [h]
      exact zero_lt_one
    · exact (mem_filter.mp h).2
  have ht' : (5 : ℝ) ≤ t := by exact_mod_cast ht
  have hs : (0 : ℝ) < 20 / ((t : ℝ)*((t : ℝ)-1)) :=
    div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  refine ⟨a,ha,fun μ ν ξ => ⟨scaledMeanWeight μ ν ξ,?_,?_,?_,?_,?_⟩⟩
  · intro x y z hn
    simp [scaledMeanWeight,meanWeight_zero μ ν ξ hn]
  · intro x y z h
    have hp := meanWeight_pos ht μ ν ξ h.1 h.2.1 h.2.2
    let row : I := (μ,ν,ξ,x,y,z)
    have hin : f row ∈ (univ : Finset I).image f := mem_image_of_mem f (mem_univ row)
    have hpositive : 0 < f row := div_pos hp hs
    have hmem : scaledMeanWeight μ ν ξ x y z ∈ S := by
      change f row ∈ S
      exact mem_insert_of_mem (mem_filter.mpr ⟨hin,hpositive⟩)
    refine ⟨min'_le _ _ hmem,?_⟩
    have hbound : meanWeight μ ν ξ x y z ≤ ∑ v, meanWeight μ ν ξ x y v :=
      single_le_sum (f := fun v => meanWeight μ ν ξ x y v)
        (fun v _ => meanWeight_nonneg _ _ _ _ _ _) (mem_univ z)
    rw [meanWeight_xy ht,pairDensity_of_present ht μ h.1] at hbound
    exact (div_le_one hs).mpr hbound
  · intro x y h
    simp only [scaledMeanWeight,← sum_div,meanWeight_xy ht,pairDensity_of_present ht μ h,div_self hs.ne']
  · intro x z h
    simp only [scaledMeanWeight,← sum_div,meanWeight_xz ht,pairDensity_of_present ht ν h,div_self hs.ne']
  · intro y z h
    simp only [scaledMeanWeight,← sum_div,meanWeight_yz ht,pairDensity_of_present ht ξ h,div_self hs.ne']

#print axioms meanWeight_xy
#print axioms meanWeight_xz
#print axioms meanWeight_yz
#print axioms meanWeight_pos
#print axioms meanWeight_zero
#print axioms layer_weights

end
end DLP.PaperC.FiveLayers
