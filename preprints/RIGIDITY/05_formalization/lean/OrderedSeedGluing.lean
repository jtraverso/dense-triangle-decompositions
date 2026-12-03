module

public import LeeLift
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace DLP.PaperC

variable {V : Type*} [Fintype V]

private theorem sum_over_fibers {I : Type*} [Fintype I] [DecidableEq I]
    (label : V → I) (f : V → ℝ) :
    (∑ z, f z) = ∑ i : I, ∑ z ∈ Finset.univ.filter (fun z => label z = i), f z :=
  (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) f).symm

/-- Gluing r layers gives unit load after scaling each layer by 1/r. -/
theorem divided_layer_load {r : ℕ} (hr : 0 < r) (layer : V → Fin r) (w : V → ℝ)
    (hw : ∀ i, (∑ z ∈ Finset.univ.filter (fun z => layer z = i), w z) = 1) :
    (∑ z, w z / (r : ℝ)) = 1 := by
  rw [← Finset.sum_div, sum_over_fibers layer w]
  simp_rw [hw]
  simp [ne_of_gt hr]

private theorem divided_layer_load_subtype {r : ℕ} (hr : 0 < r) (layer : V → Fin r)
    (w : ∀ i, {v // layer v = i} → ℝ) (hw : ∀ i, (∑ v, w i v) = 1) :
    (∑ v : V, w (layer v) ⟨v, rfl⟩ / (r : ℝ)) = 1 := by
  apply divided_layer_load hr layer
  intro i
  rw [Finset.sum_subtype (p := fun v => layer v = i) _ (fun v => by simp)]
  calc
    (∑ v : {v // layer v = i}, w (layer v.1) ⟨v.1, rfl⟩) = ∑ v, w i v := by
      apply Finset.sum_congr rfl
      rintro ⟨v, hv⟩ _
      subst i
      rfl
    _ = 1 := hw i

/-- Assemble layer-triple weights into one ordered role table with unit loads
on all three pairs of roles and pointwise bounds scaled by 1/r. -/
theorem orderedRoleWeights_of_layers
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] {r : ℕ} (hr : 0 < r)
    (la : A → Fin r) (lb : B → Fin r) (lc : C → Fin r)
    (ab : A → B → Prop) (ac : A → C → Prop) (bc : B → C → Prop)
    (lo hi : ℝ)
    (w : ∀ i j k, {a // la a = i} → {b // lb b = j} → {c // lc c = k} → ℝ)
    (hzero : ∀ i j k a b c, ¬ (ab a.1 b.1 ∧ ac a.1 c.1 ∧ bc b.1 c.1) →
      w i j k a b c = 0)
    (hbounds : ∀ i j k a b c, ab a.1 b.1 ∧ ac a.1 c.1 ∧ bc b.1 c.1 →
      lo ≤ w i j k a b c ∧ w i j k a b c ≤ hi)
    (hab : ∀ i j k a b, ab a.1 b.1 → (∑ c, w i j k a b c) = 1)
    (hac : ∀ i j k a c, ac a.1 c.1 → (∑ b, w i j k a b c) = 1)
    (hbc : ∀ i j k b c, bc b.1 c.1 → (∑ a, w i j k a b c) = 1) :
    ∃ W : A → B → C → ℝ,
      (∀ a b c, ¬ (ab a b ∧ ac a c ∧ bc b c) → W a b c = 0) ∧
      (∀ a b c, ab a b ∧ ac a c ∧ bc b c → lo / (r : ℝ) ≤ W a b c ∧
        W a b c ≤ hi / (r : ℝ)) ∧
      (∀ a b, ab a b → (∑ c, W a b c) = 1) ∧
      (∀ a c, ac a c → (∑ b, W a b c) = 1) ∧
      (∀ b c, bc b c → (∑ a, W a b c) = 1) := by
  let W a b c := w (la a) (lb b) (lc c) ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ / (r : ℝ)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c h
    simp [W, hzero (la a) (lb b) (lc c) ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ h]
  · intro a b c h
    obtain ⟨hl, hu⟩ := hbounds (la a) (lb b) (lc c) ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ h
    exact ⟨div_le_div_of_nonneg_right hl (Nat.cast_nonneg r),
      div_le_div_of_nonneg_right hu (Nat.cast_nonneg r)⟩
  · intro a b h
    exact divided_layer_load_subtype hr lc (fun k c => w (la a) (lb b) k ⟨a, rfl⟩ ⟨b, rfl⟩ c)
      (fun k => hab (la a) (lb b) k ⟨a, rfl⟩ ⟨b, rfl⟩ h)
  · intro a c h
    exact divided_layer_load_subtype hr lb (fun j b => w (la a) j (lc c) ⟨a, rfl⟩ b ⟨c, rfl⟩)
      (fun j => hac (la a) j (lc c) ⟨a, rfl⟩ ⟨c, rfl⟩ h)
  · intro b c h
    exact divided_layer_load_subtype hr la (fun i a => w i (lb b) (lc c) a ⟨b, rfl⟩ ⟨c, rfl⟩)
      (fun i => hbc i (lb b) (lc c) ⟨b, rfl⟩ ⟨c, rfl⟩ h)

/-- The role coordinates always refer to physical vertices, even when colors repeat. -/
def LeeFace (adj : V → V → Prop) (color : V → LeeColor) (u v z : V) : Prop :=
  adj u v ∧ adj u z ∧ adj v z ∧ color u + color v + color z ≠ 0

structure LeeOrderedWeights (adj : V → V → Prop) (color : V → LeeColor) where
  weight : V → V → V → ℝ
  zero_outside : ∀ u v z, ¬ LeeFace adj color u v z → weight u v z = 0
  load_first_pair : ∀ u v i, adj u v → color u + color v + i ≠ 0 →
    (∑ z ∈ Finset.univ.filter (fun z => color z = i), weight u v z) = 1
  load_outer_pair : ∀ u v i, adj u v → color u + color v + i ≠ 0 →
    (∑ z ∈ Finset.univ.filter (fun z => color z = i), weight u z v) = 1
  load_last_pair : ∀ u v i, adj u v → color u + color v + i ≠ 0 →
    (∑ z ∈ Finset.univ.filter (fun z => color z = i), weight z u v) = 1

private theorem lee_weight_sum (color : V → LeeColor) (f : V → ℝ) (p : LeeColor)
    (hzero : ∀ z, p + color z = 0 → f z = 0)
    (hone : ∀ i, p + i ≠ 0 →
      (∑ z ∈ Finset.univ.filter (fun z => color z = i), f z) = 1) :
    (∑ z, f z) = 3 := by
  rw [sum_over_fibers color f]
  have hbad : (∑ z ∈ Finset.univ.filter (fun z => color z = -p), f z) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    apply hzero
    rw [(Finset.mem_filter.mp hz).2, add_neg_cancel]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (-p)), hbad, add_zero]
  have hgood (i : LeeColor) (hi : i ∈ Finset.univ.erase (-p)) :
      (∑ z ∈ Finset.univ.filter (fun z => color z = i), f z) = 1 := by
    apply hone
    exact fun heq => (Finset.mem_erase.mp hi).1 (eq_neg_of_add_eq_zero_right heq)
  rw [Finset.sum_congr rfl hgood]
  simp

namespace LeeOrderedWeights

variable {adj : V → V → Prop} {color : V → LeeColor}
variable (W : LeeOrderedWeights adj color)

/-- The six permutations, with a correction for the three permitted color roles. -/
noncomputable def symmetricWeight (u v z : V) : ℝ :=
  (W.weight u v z + W.weight v u z + W.weight u z v +
    W.weight v z u + W.weight z u v + W.weight z v u) / 18

theorem symmetricWeight_swap (u v z : V) :
    W.symmetricWeight u v z = W.symmetricWeight v u z := by
  unfold symmetricWeight
  ring

theorem symmetricWeight_cycle (u v z : V) :
    W.symmetricWeight u v z = W.symmetricWeight v z u := by
  unfold symmetricWeight
  ring

/-- Each of the six role placements accounts for three allowed third colors. -/
theorem symmetricWeight_edge_load (hSymm : ∀ ⦃x y⦄, adj x y → adj y x) {u v : V} (huv : adj u v) :
    (∑ z : V, W.symmetricWeight u v z) = 1 := by
  have first (x y : V) (hxy : adj x y) : (∑ z, W.weight x y z) = 3 := by
    apply lee_weight_sum color _ (color x + color y)
    · intro z hz
      exact W.zero_outside x y z (fun h => h.2.2.2 hz)
    · intro i hi
      exact W.load_first_pair x y i hxy hi
  have outer (x y : V) (hxy : adj x y) : (∑ z, W.weight x z y) = 3 := by
    apply lee_weight_sum color _ (color x + color y)
    · intro z hz
      exact W.zero_outside x z y (fun h => h.2.2.2 (by
        simpa only [add_assoc, add_comm (color y) (color z)] using hz))
    · intro i hi
      exact W.load_outer_pair x y i hxy hi
  have last (x y : V) (hxy : adj x y) : (∑ z, W.weight z x y) = 3 := by
    apply lee_weight_sum color _ (color x + color y)
    · intro z hz
      exact W.zero_outside z x y (fun h => h.2.2.2 (by
        simpa only [add_assoc, add_left_comm, add_comm] using hz))
    · intro i hi
      exact W.load_last_pair x y i hxy hi
  have hvu := hSymm huv
  unfold symmetricWeight
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, first u v huv, first v u hvu,
    outer u v huv, outer v u hvu, last u v huv, last v u hvu]
  norm_num

omit [Fintype V] in
private theorem face_swap (hSymm : ∀ ⦃x y⦄, adj x y → adj y x) (u v z : V) :
    LeeFace adj color u v z ↔ LeeFace adj color v u z := by
  have hadd : color u + color v + color z = color v + color u + color z := by
    rw [add_comm (color u) (color v)]
  unfold LeeFace
  rw [hadd]
  exact ⟨fun h => ⟨hSymm h.1, h.2.2.1, h.2.1, h.2.2.2⟩,
    fun h => ⟨hSymm h.1, h.2.2.1, h.2.1, h.2.2.2⟩⟩

omit [Fintype V] in
private theorem face_cycle (hSymm : ∀ ⦃x y⦄, adj x y → adj y x) (u v z : V) :
    LeeFace adj color u v z ↔ LeeFace adj color v z u := by
  have hadd : color u + color v + color z = color v + color z + color u := by
    ac_rfl
  unfold LeeFace
  rw [hadd]
  exact ⟨fun h => ⟨h.2.2.1, hSymm h.1, hSymm h.2.1, h.2.2.2⟩,
    fun h => ⟨hSymm h.2.1, hSymm h.2.2.1, h.1, h.2.2.2⟩⟩

theorem symmetricWeight_zero_outside (hSymm : ∀ ⦃x y⦄, adj x y → adj y x) {u v z : V}
    (h : ¬ LeeFace adj color u v z) : W.symmetricWeight u v z = 0 := by
  have h1 := mt (face_swap hSymm u v z).mpr h
  have h2 := mt (face_cycle hSymm v u z).mpr h1
  have h3 := mt (face_cycle hSymm u v z).mpr h
  have h4 := mt (face_cycle hSymm v z u).mpr h3
  have h5 := mt (face_swap hSymm v z u).mpr h3
  simp [symmetricWeight, W.zero_outside _ _ _ h, W.zero_outside _ _ _ h1,
    W.zero_outside _ _ _ h2, W.zero_outside _ _ _ h3,
    W.zero_outside _ _ _ h4, W.zero_outside _ _ _ h5]

theorem symmetricWeight_bounds (hSymm : ∀ ⦃x y⦄, adj x y → adj y x) (lo hi : ℝ)
    (hbound : ∀ u v z, LeeFace adj color u v z → lo ≤ W.weight u v z ∧ W.weight u v z ≤ hi)
    {u v z : V} (h : LeeFace adj color u v z) :
    lo / 3 ≤ W.symmetricWeight u v z ∧ W.symmetricWeight u v z ≤ hi / 3 := by
  have h1 := (face_swap hSymm u v z).mp h
  have h2 := (face_cycle hSymm v u z).mp h1
  have h3 := (face_cycle hSymm u v z).mp h
  have h4 := (face_cycle hSymm v z u).mp h3
  have h5 := (face_swap hSymm v z u).mp h3
  have ha := hbound _ _ _ h
  have hb := hbound _ _ _ h1
  have hc := hbound _ _ _ h2
  have hd := hbound _ _ _ h3
  have he := hbound _ _ _ h4
  have hf := hbound _ _ _ h5
  unfold symmetricWeight
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, he.1, he.2, hf.1, hf.2]

variable [DecidableEq V]

/-- Sum the role weights over the ordered enumerations of a physical triangle. -/
noncomputable def faceWeight (T : Finset V) : ℝ :=
  (∑ u ∈ T, ∑ v ∈ T.erase u, ∑ z ∈ (T.erase u).erase v, W.weight u v z) / 18

theorem faceWeight_triple {u v z : V} (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) :
    W.faceWeight {u, v, z} = W.symmetricWeight u v z := by
  unfold faceWeight symmetricWeight
  simp [Finset.sum_insert, Finset.erase_insert_of_ne, huv, huz, hvz]
  ring

theorem faceWeight_triple_bounds (hSymm : ∀ ⦃x y⦄, adj x y → adj y x)
    (hLoop : ∀ x, ¬ adj x x) (lo hi : ℝ)
    (hbound : ∀ u v z, LeeFace adj color u v z → lo ≤ W.weight u v z ∧ W.weight u v z ≤ hi)
    {u v z : V} (h : LeeFace adj color u v z) :
    lo / 3 ≤ W.faceWeight {u, v, z} ∧ W.faceWeight {u, v, z} ≤ hi / 3 := by
  have ne {x y : V} (hxy : adj x y) : x ≠ y := by
    intro eq
    subst y
    exact hLoop x hxy
  rw [W.faceWeight_triple (ne h.1) (ne h.2.1) (ne h.2.2.1)]
  exact W.symmetricWeight_bounds hSymm lo hi hbound h

/-- Physical faces through an edge, counted as vertex sets. -/
noncomputable def facesThrough (adj : V → V → Prop) (color : V → LeeColor)
    (u v : V) : Finset (Finset V) := by
  classical
  exact (Finset.univ.filter (LeeFace adj color u v)).image
    (fun z => ({u, v, z} : Finset V))

/-- The symmetric seed has unit load when triangles are counted once as vertex sets. -/
theorem faceWeight_edge_load (hSymm : ∀ ⦃x y⦄, adj x y → adj y x) (hLoop : ∀ x, ¬ adj x x)
    {u v : V} (huv : adj u v) :
    (∑ T ∈ facesThrough adj color u v, W.faceWeight T) = 1 := by
  classical
  unfold facesThrough
  have ne {x y : V} (hxy : adj x y) : x ≠ y := by
    intro eq
    subst y
    exact hLoop x hxy
  have inj : Set.InjOn (fun z => ({u, v, z} : Finset V))
      (Finset.univ.filter (LeeFace adj color u v)) := by
    intro x hx y _ eq
    have hvalid := (Finset.mem_filter.mp hx).2
    change ({u, v, x} : Finset V) = {u, v, y} at eq
    have hm : x ∈ ({u, v, y} : Finset V) := by rw [← eq]; simp
    simpa [Ne.symm (ne hvalid.2.1), Ne.symm (ne hvalid.2.2.1)] using hm
  rw [Finset.sum_image inj]
  calc
    _ = ∑ z ∈ Finset.univ.filter (LeeFace adj color u v), W.symmetricWeight u v z := by
      apply Finset.sum_congr rfl
      intro z hz
      have hvalid := (Finset.mem_filter.mp hz).2
      exact W.faceWeight_triple (ne huv) (ne hvalid.2.1) (ne hvalid.2.2.1)
    _ = ∑ z, W.symmetricWeight u v z := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : LeeFace adj color u v z
      · simp [h]
      · simp [h, W.symmetricWeight_zero_outside hSymm h]
    _ = 1 := W.symmetricWeight_edge_load hSymm huv

end LeeOrderedWeights

#print axioms divided_layer_load
#print axioms orderedRoleWeights_of_layers
#print axioms LeeOrderedWeights.symmetricWeight_edge_load
#print axioms LeeOrderedWeights.symmetricWeight_zero_outside
#print axioms LeeOrderedWeights.symmetricWeight_bounds
#print axioms LeeOrderedWeights.faceWeight_edge_load
#print axioms LeeOrderedWeights.faceWeight_triple_bounds

end DLP.PaperC
