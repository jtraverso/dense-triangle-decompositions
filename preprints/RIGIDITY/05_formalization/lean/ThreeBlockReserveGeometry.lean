module

public import RequestProject.TypedTriangle.ApplicationsOctahedronTransport

@[expose] public section

namespace DLP.PaperC

open Finset TypedTriangle TypedTriangle.Applications
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V]

/-- Templates in the scale induction have independent cells. -/
def SupportsPair (F : Set (Multiset I)) (i j : I) : Prop :=
  ∃ k, ({i, j, k} : Multiset I) ∈ F

theorem SupportsPair.symm {F : Set (Multiset I)} {i j : I}
    (h : SupportsPair F i j) : SupportsPair F j i := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by simpa [Multiset.cons_swap] using hk⟩

private theorem triple_swap_last (i j k : I) :
    ({i,j,k} : Multiset I) = {i,k,j} := by
  exact congrArg (Multiset.cons i) (Multiset.cons_swap j k 0)

private theorem triple_rotate (i j k : I) :
    ({i,j,k} : Multiset I) = {j,k,i} :=
  (Multiset.cons_swap i j {k}).trans (triple_swap_last j i k)

theorem SupportsPair.of_triple {F : Set (Multiset I)} {i j k : I}
    (h : ({i,j,k} : Multiset I) ∈ F) :
    SupportsPair F i j ∧ SupportsPair F i k ∧ SupportsPair F j k :=
  ⟨⟨k,h⟩, ⟨j,triple_swap_last _ _ _ ▸ h⟩, ⟨i,triple_rotate _ _ _ ▸ h⟩⟩

/-- Vertices of the indicated cell adjacent to the entire prescribed root set. -/
def reserveClonePool (H : Host V I) (i : I) (roots exclude : Finset V) : Finset V :=
  univ.filter fun x => H.lab x = i ∧ (∀ v ∈ roots, H.G.Adj x v) ∧ x ∉ exclude

/-- The geometric input used for reserve hinges. The excluded set has size
at most five and a clone must meet at most four prescribed neighbors. -/
def ReserveCloneSupply (H : Host V I) (F : Set (Multiset I)) (m : ℕ) : Prop :=
  ∀ i roots exclude, roots.card ≤ 4 → exclude.card ≤ 5 →
    (∀ v ∈ roots, SupportsPair F i (H.lab v)) →
    m ≤ (reserveClonePool H i roots exclude).card

private theorem mem_reserveClonePool {H : Host V I} {i : I} {r b : Finset V} {x : V} :
    x ∈ reserveClonePool H i r b ↔
      H.lab x = i ∧ (∀ v ∈ r, H.G.Adj x v) ∧ x ∉ b := by
  simp [reserveClonePool]

theorem reserve_exists_clone {H : Host V I} {F : Set (Multiset I)} {m : ℕ}
    (h : ReserveCloneSupply H F m) (hm : 0 < m)
    (i : I) (roots exclude : Finset V) (hr : roots.card ≤ 4) (he : exclude.card ≤ 5)
    (hp : ∀ v ∈ roots, SupportsPair F i (H.lab v)) :
    ∃ x, H.lab x = i ∧ (∀ v ∈ roots, H.G.Adj x v) ∧ x ∉ exclude := by
  obtain ⟨x, hx⟩ := card_pos.mp (hm.trans_le (h i roots exclude hr he hp))
  exact ⟨x, mem_reserveClonePool.mp hx⟩

/-- The raw common-neighbor count loses at most five choices to exclusions. -/
theorem reserveCloneSupply_of_raw_counts {H : Host V I} {F : Set (Multiset I)} {m : ℕ}
    (h : ∀ i roots, roots.card ≤ 4 →
      (∀ v ∈ roots, SupportsPair F i (H.lab v)) →
      m + 5 ≤ (reserveClonePool H i roots ∅).card) :
    ReserveCloneSupply H F m := by
  intro i roots exclude hr he hs
  have hc := h i roots hr hs
  have hsub : reserveClonePool H i roots ∅ ⊆
      reserveClonePool H i roots exclude ∪ exclude := by
    intro x hx
    obtain ⟨hi, ha, _⟩ := mem_reserveClonePool.mp hx
    by_cases hx' : x ∈ exclude
    · exact mem_union.mpr (Or.inr hx')
    · exact mem_union.mpr (Or.inl (mem_reserveClonePool.mpr ⟨hi,ha,hx'⟩))
  have hb := (card_le_card hsub).trans (card_union_le _ _)
  omega

omit [Fintype V] in
theorem reserve_labelled_triple {H : Host V I} {F : Set (Multiset I)}
    {u v a : V} (huv : H.G.Adj u v) (hua : H.G.Adj u a) (hva : H.G.Adj v a)
    (hF : ({H.lab u, H.lab v, H.lab a} : Multiset I) ∈ F) :
    IsAllowed H F {u, v, a} := by
  refine ⟨by simp [huv.ne, hua.ne, hva.ne], ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | contradiction | assumption | exact SimpleGraph.Adj.symm (by assumption)
  · simpa [Finset.insert_val_of_notMem, huv.ne, hua.ne, hva.ne] using hF

omit [Fintype V] in
theorem reserve_allowed_data {H : Host V I} {F : Set (Multiset I)} {u v a : V}
    (h : IsAllowed H F {u, v, a}) :
    H.G.Adj u v ∧ H.G.Adj u a ∧ H.G.Adj v a ∧
      ({H.lab u, H.lab v, H.lab a} : Multiset I) ∈ F := by
  obtain ⟨huv, hua, hva⟩ := distinct_of_card_three h.1
  exact ⟨h.2.1 u (by simp) v (by simp) huv,
    h.2.1 u (by simp) a (by simp) hua, h.2.1 v (by simp) a (by simp) hva,
    by simpa [Finset.insert_val_of_notMem, huv, hua, hva] using h.2.2⟩

theorem commonNbrCond_of_reserveCloneSupply {H : Host V I} {F : Set (Multiset I)}
    {m : ℕ} {α : ℝ} (h : ReserveCloneSupply H F m)
    (hα : α * Fintype.card V ≤ (m : ℝ)) : CommonNbrCond H F α := by
  intro u v _ k hF
  have huk : SupportsPair F (H.lab u) k :=
    ⟨H.lab v, triple_swap_last _ _ _ ▸ hF⟩
  have hvk : SupportsPair F (H.lab v) k :=
    ⟨H.lab u, triple_rotate _ _ _ ▸ hF⟩
  have hsize := h k {u, v} ∅ (card_le_two.trans (by decide)) (by simp) (by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact huk.symm
    · exact hvk.symm)
  have hset : reserveClonePool H k {u, v} ∅ ⊆ commonNbrs H k u v := by
    intro x hx
    obtain ⟨hl, ha, _⟩ := mem_reserveClonePool.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (ha u (by simp)).symm, (ha v (by simp)).symm, hl⟩
  exact hα.trans (by exact_mod_cast hsize.trans (card_le_card hset))

/-- The clone supply produces genuinely distinct order-six hinges, with no
loss in the product of the two pool sizes. -/
theorem reserve_hinges_card {H : Host V I} {F : Set (Multiset I)} {m : ℕ}
    (h : ReserveCloneSupply H F m) (u v a b : V) (hab : a ≠ b)
    (hTa : IsAllowed H F {u, v, a}) (hTb : IsAllowed H F {u, v, b}) :
    m^2 ≤ (hinges H F u v a b 6).card := by
  obtain ⟨huv, hua, hva, ha⟩ := reserve_allowed_data hTa
  obtain ⟨_, hub, hvb, hb⟩ := reserve_allowed_data hTb
  let R : Finset V := {u, v, a, b}
  let X := reserveClonePool H (H.lab u) {v, a, b} R
  let Y (x : V) := reserveClonePool H (H.lab v) {u, a, b, x} (insert x R)
  let P := X.sigma Y
  have huvF : SupportsPair F (H.lab u) (H.lab v) := ⟨H.lab a, ha⟩
  have huaF : SupportsPair F (H.lab u) (H.lab a) :=
    ⟨H.lab v, triple_swap_last _ _ _ ▸ ha⟩
  have hubF : SupportsPair F (H.lab u) (H.lab b) :=
    ⟨H.lab v, triple_swap_last _ _ _ ▸ hb⟩
  have hvaF : SupportsPair F (H.lab v) (H.lab a) :=
    ⟨H.lab u, triple_rotate _ _ _ ▸ ha⟩
  have hvbF : SupportsPair F (H.lab v) (H.lab b) :=
    ⟨H.lab u, triple_rotate _ _ _ ▸ hb⟩
  have hX : m ≤ X.card := h _ _ _ (card_le_three.trans (by decide))
      (card_le_four.trans (by decide)) (by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact huvF
    · exact huaF
    · exact hubF)
  have hY (x : V) (hx : x ∈ X) : m ≤ (Y x).card := h _ _ _
      card_le_four (by simpa [R] using (card_le_five (α := V) (a := x)
        (b := u) (c := v) (d := a) (e := b))) (by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact huvF.symm
    · exact hvaF
    · exact hvbF
    · rw [(mem_reserveClonePool.mp hx).1]
      exact huvF.symm)
  have hcount : m^2 ≤ P.card := by
    change m^2 ≤ (X.sigma Y).card
    rw [card_sigma, pow_two]
    calc
      m * m ≤ X.card * m := Nat.mul_le_mul_right _ hX
      _ = ∑ _x ∈ X, m := by simp
      _ ≤ ∑ x ∈ X, (Y x).card := sum_le_sum hY
  have hdistinct (z : ↥P) :
      z.val.1 ≠ u ∧ z.val.1 ≠ v ∧ z.val.1 ≠ a ∧ z.val.1 ≠ b ∧
      z.val.2 ≠ u ∧ z.val.2 ≠ v ∧ z.val.2 ≠ a ∧ z.val.2 ≠ b ∧
      z.val.2 ≠ z.val.1 := by
    obtain ⟨hx, hy⟩ := mem_sigma.mp z.property
    have hx' := (mem_reserveClonePool.mp hx).2.2
    have hy' := (mem_reserveClonePool.mp hy).2.2
    simp only [R, mem_insert, mem_singleton, not_or] at hx' hy'
    exact ⟨hx'.1,hx'.2.1,hx'.2.2.1,hx'.2.2.2,
      hy'.2.1,hy'.2.2.1,hy'.2.2.2.1,hy'.2.2.2.2,hy'.1⟩
  let f (z : ↥P) : Fin 6 ↪ V := ⟨![u,v,a,b,z.val.1,z.val.2], by
    obtain ⟨hxu,hxv,hxa,hxb,hyu,hyv,hya,hyb,hyx⟩ := hdistinct z
    have huv' := huv.ne
    have hua' := hua.ne
    have hva' := hva.ne
    have hub' := hub.ne
    have hvb' := hvb.ne
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
  let J (z : ↥P) := Octahedron.coreImage (f z)
  have hAllowed (z : ↥P) : ∀ T ∈ Octahedron.mode 2 3 ∪ Octahedron.mode 3 2,
      IsAllowed H F (T.map (f z)) := by
    obtain ⟨hx, hy⟩ := mem_sigma.mp z.property
    obtain ⟨hxc,hxs,_⟩ := mem_reserveClonePool.mp hx
    obtain ⟨hyc,hys,_⟩ := mem_reserveClonePool.mp hy
    have hxv := hxs v (by simp)
    have hxa := hxs a (by simp)
    have hxb := hxs b (by simp)
    have huy := (hys u (by simp)).symm
    have hya := hys a (by simp)
    have hyb := hys b (by simp)
    have hxy := (hys z.val.1 (by simp)).symm
    intro T hT
    simp only [mem_union, Octahedron.mode, mem_insert, mem_singleton] at hT
    rcases hT with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    all_goals simp only [map_insert,map_singleton]
    · exact reserve_labelled_triple huy hua hya (by simpa [f,hyc] using ha)
    · exact reserve_labelled_triple hxv hxa hva (by simpa [f,hxc] using ha)
    · exact reserve_labelled_triple hxy hxb hyb (by simpa [f,hxc,hyc] using hb)
    · exact reserve_labelled_triple huy hub hyb (by simpa [f,hyc] using hb)
    · exact reserve_labelled_triple hxv hxb hvb (by simpa [f,hxc] using hb)
    · exact reserve_labelled_triple hxy hxa hya (by simpa [f,hxc,hyc] using ha)
  have hsub : univ.image J ⊆ hinges H F u v a b 6 := by
    intro E hE
    obtain ⟨z,_,rfl⟩ := mem_image.mp hE
    have hh := Octahedron.hinge_of_modes H F (f z) (hAllowed z)
    have hc := Octahedron.card_support_coreImage (f z)
    exact mem_filter.mpr ⟨mem_univ _,hh,hc⟩
  have hinj : Function.Injective J := by
    intro z z' he
    have hy : s((f z) 0,(f z) 5) ∈ J z := (Octahedron.edge_at_zero (f z) ((f z) 5)).mpr rfl
    have hx : s((f z) 1,(f z) 4) ∈ J z := (Octahedron.edge_at_one (f z) ((f z) 4)).mpr rfl
    rw [he] at hy hx
    have hy' := (Octahedron.edge_at_zero (f z') ((f z) 5)).mp hy
    have hx' := (Octahedron.edge_at_one (f z') ((f z) 4)).mp hx
    apply Subtype.ext
    exact Sigma.ext (show z.val.1 = z'.val.1 from hx') (heq_of_eq (show z.val.2 = z'.val.2 from hy'))
  have hc : (univ.image J).card = P.card := by
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
  exact hcount.trans (hc ▸ card_le_card hsub)

theorem hingeCond_of_reserveCloneSupply {H : Host V I} {F : Set (Multiset I)}
    {m : ℕ} {α : ℝ} (h : ReserveCloneSupply H F m)
    (hα : α * (Fintype.card V : ℝ)^2 ≤ (m : ℝ)^2) : HingeCond H F α 6 := by
  intro u v a b hab ha hb
  have hc := reserve_hinges_card h u v a b hab ha hb
  exact ⟨6,le_rfl,le_rfl,hα.trans (by exact_mod_cast hc)⟩

#print axioms commonNbrCond_of_reserveCloneSupply
#print axioms reserveCloneSupply_of_raw_counts
#print axioms reserve_hinges_card
#print axioms hingeCond_of_reserveCloneSupply

end

end DLP.PaperC
