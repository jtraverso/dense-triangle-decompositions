import ThreeBlockPlacementCountOrder
import ThreeBlockPlacementEstimates
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable def placementProfileCap {C : Type*} (size : C → ℝ) (W : ℝ)
    (p : ℕ) (x : C) : ℕ :=
  ⌊(p : ℝ)/size x+W⌋₊

/-- The three normalized terms in (9), in the order of the moving
column and the two pairs that meet it. -/
noncomputable def placementRelativeCost (p m a b W H q : ℝ) : ℝ :=
  1/m + W/p +
    (H*(1/m + 1/a + 2*W/p) +
      (4*q+2)*(p/(m*a) + W/m + W/a + W^2/p)) +
    (H*(1/m + 1/b + 2*W/p) +
      (4*q+2)*(p/(m*b) + W/m + W/b + W^2/p))

theorem placement_relative_cost (p m a b W H q : ℝ)
    (hp : 0 < p) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    let d := p/m+W
    let e := p/a+W
    let f := p/b+W
    (d + d*(H+2*q*e+e) + e*(H+2*q*d+d) +
      d*(H+2*q*f+f) + f*(H+2*q*d+d))/p =
        placementRelativeCost p m a b W H q := by
  dsimp
  unfold placementRelativeCost
  have h₁ := @scale_switch_pair_expansion p m a W H q hp hm ha
  have h₂ := @scale_switch_pair_expansion p m b W H q hp hm hb
  dsimp at h₁ h₂
  have h₀ : (p/m+W)/p = 1/m+W/p := by
    rw [add_div]
    field_simp
  calc
    _ = (p/m+W)/p +
        ((p/m+W)*(H+2*q*(p/a+W)+(p/a+W))+(p/a+W)*(H+2*q*(p/m+W)+(p/m+W)))/p +
        ((p/m+W)*(H+2*q*(p/b+W)+(p/b+W))+(p/b+W)*(H+2*q*(p/m+W)+(p/m+W)))/p := by ring
    _ = _ := by rw [h₀,h₁,h₂]

/-- The actual integer obstruction is below the normalized real
bound, including the floors used for the vertex degree caps. -/
theorem placement_count_cost_of_relative {C : Type*} (size : C → ℝ)
    (W : ℝ) (p H q : ℕ) (a b c : C)
    (hp : 0 < p) (hW : 0 ≤ W)
    (ha : 0 < size a) (hb : 0 < size b) (hc : 0 < size c)
    (h : placementRelativeCost p (size a) (size b) (size c) W H q < 1) :
    placementCountCost (placementProfileCap size W p) H q a b c < p := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let d : C → ℝ := fun x => (p : ℝ)/size x+W
  have hf (x : C) (hx : 0 < size x) :
      (placementProfileCap size W p x : ℝ) ≤ d x :=
    Nat.floor_le (add_nonneg (div_nonneg hp'.le hx.le) hW)
  have hA := hf a ha
  have hB := hf b hb
  have hC := hf c hc
  have hReal : (placementCountCost (placementProfileCap size W p) H q a b c : ℝ) ≤
      d a + d a*(H+2*q*d b+d b) + d b*(H+2*q*d a+d a) +
        d a*(H+2*q*d c+d c) + d c*(H+2*q*d a+d a) := by
    unfold placementCountCost
    push_cast
    gcongr
  have hDiv := placement_relative_cost p (size a) (size b) (size c) W H q hp' ha hb hc
  have hLess : d a + d a*(H+2*q*d b+d b) + d b*(H+2*q*d a+d a) +
      d a*(H+2*q*d c+d c) + d c*(H+2*q*d a+d a) < (p : ℝ) := by
    have hd :
        (d a + d a*(H+2*q*d b+d b) + d b*(H+2*q*d a+d a) +
          d a*(H+2*q*d c+d c) + d c*(H+2*q*d a+d a)) / (p : ℝ) < 1 := by
      rw [show (d a + d a*(H+2*q*d b+d b) + d b*(H+2*q*d a+d a) +
          d a*(H+2*q*d c+d c) + d c*(H+2*q*d a+d a)) / (p : ℝ) =
            placementRelativeCost p (size a) (size b) (size c) W H q by
        exact hDiv]
      exact h
    simpa only [one_mul] using (div_lt_iff₀ hp').1 hd
  exact_mod_cast hReal.trans_lt hLess

/-- A uniform sufficient bound for (9). The two terms involving the
old degree are controlled by the scale separation and (10). -/
theorem placement_relative_cost_bound {p m a b m₀ W E F q A b₀ δ ε : ℝ}
    (hm₀ : 0 < m₀) (hm : m₀ ≤ m) (ha : m₀ ≤ a) (hb : m₀ ≤ b)
    (hW : 0 ≤ W) (hE : 0 ≤ E) (hF : 0 ≤ F) (hq : 0 ≤ q)
    (hA : 0 < A) (hb₀ : 0 < b₀) (hp : b₀ ≤ p)
    (hLarge : A*(E+1) ≤ p) (hGap : E ≤ ε*m₀)
    (hpa : p/(m*a) ≤ δ) (hpb : p/(m*b) ≤ δ) :
    placementRelativeCost p m a b W (E+F) q ≤
      1/m₀+W/b₀ +
        2*(2*(ε+F/m₀) + 2*(W/A+W*F/b₀) +
          (4*q+2)*(δ+2*(W/m₀)+W^2/b₀)) := by
  have hpos : 0 < p := hb₀.trans_le hp
  have hHole x (hx : m₀ ≤ x) :
      (E+F)/x ≤ ε+F/m₀ := by
    calc
      _ ≤ (E+F)/m₀ := div_le_div_of_nonneg_left (add_nonneg hE hF) hm₀ hx
      _ = E/m₀+F/m₀ := add_div _ _ _
      _ ≤ ε+F/m₀ := add_le_add ((div_le_iff₀ hm₀).2 hGap) le_rfl
  have hOld := scale_switch_old_holes hW hF hA hb₀ hLarge hp
  have hWidth x (hx : m₀ ≤ x) : W/x ≤ W/m₀ := div_le_div_of_nonneg_left hW hm₀ hx
  have hLast : W^2/p ≤ W^2/b₀ := div_le_div_of_nonneg_left (sq_nonneg _) hb₀ hp
  have hTerm x (hx : m₀ ≤ x) (hDensity : p/(m*x) ≤ δ) :
      (E+F)*(1/m+1/x+2*W/p) + (4*q+2)*(p/(m*x)+W/m+W/x+W^2/p) ≤
        2*(ε+F/m₀) + 2*(W/A+W*F/b₀) + (4*q+2)*(δ+2*(W/m₀)+W^2/b₀) := by
    have hAdd : p/(m*x)+W/m+W/x+W^2/p ≤ δ+2*(W/m₀)+W^2/b₀ := by
      linarith only [hDensity,hWidth m hm,hWidth x hx,hLast]
    have hTerm := mul_le_mul_of_nonneg_left hAdd (show 0 ≤ 4*q+2 by positivity)
    have hRewrite : (E+F)*(1/m+1/x+2*W/p) = (E+F)/m+(E+F)/x+2*(W*(E+F)/p) := by ring
    rw [hRewrite]
    linarith only [hTerm,hHole m hm,hHole x hx,hOld]
  unfold placementRelativeCost
  linarith only [hTerm a ha hpa,hTerm b hb hpb,
    div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hm₀ hm,
    div_le_div_of_nonneg_left hW hb₀ hp]

/-- A numerical choice for the thin table phase. The factor A is
fixed from the record width before the bounded preliminary loss F
is given. All later choices are independent of the actual sizes. -/
theorem placement_choose_scale_budget (W q : ℝ) (hW : 0 ≤ W) (hq : 0 ≤ q) :
    ∃ A : ℝ, 0 < A ∧ ∀ F : ℝ, 0 ≤ F →
      ∃ (m₀ b₀ δ ε : ℝ), 0 < m₀ ∧ 0 < b₀ ∧ 0 < δ ∧ 0 < ε ∧
        ∀ m b : ℝ, m₀ ≤ m → b₀ ≤ b →
          1/m+W/b +
            2*(2*(ε+F/m) + 2*(W/A+W*F/b) +
              (4*q+2)*(δ+2*(W/m)+W^2/b)) < 1 := by
  let A := 1+64*W
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro F hF
  let Q := 4*q+2
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let X := 1+4*F+4*Q*W
  let Y := W+4*W*F+2*Q*W^2
  let m₀ := 1+64*X
  let b₀ := 1+64*Y
  let δ := 1/(64*Q)
  let ε : ℝ := 1/64
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hm : 0 < m₀ := by dsimp [m₀]; positivity
  have hb : 0 < b₀ := by dsimp [b₀]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨m₀,b₀,δ,ε,hm,hb,hδ,by norm_num [ε],?_⟩
  intro m b hSize hCount
  have hM : X/m ≤ 1/64 := by
    apply (div_le_iff₀ (hm.trans_le hSize)).2
    dsimp [m₀] at hSize
    linarith only [hSize]
  have hB : Y/b ≤ 1/64 := by
    apply (div_le_iff₀ (hb.trans_le hCount)).2
    dsimp [b₀] at hCount
    linarith only [hCount]
  have hAw : W/A ≤ 1/64 := by
    apply (div_le_iff₀ hA).2
    dsimp [A]
    linarith
  have hDelta : Q*δ = 1/64 := by dsimp [δ]; field_simp
  have he :
      1/m+W/b +
        2*(2*(ε+F/m) + 2*(W/A+W*F/b) + (4*q+2)*(δ+2*(W/m)+W^2/b)) =
        X/m + Y/b + 4*ε + 4*(W/A) + 2*(Q*δ) := by
    dsimp only [X,Y,Q]
    ring
  rw [he,hDelta]
  dsimp [ε]
  linarith only [hM,hB,hAw]

/-- The written relative inequalities suffice for the actual ordered
table phase, uniformly over the sizes and the realized prefixes. -/
theorem placement_pack_by_density_budget {V C I : Type*} [Fintype V] {cell : V → C}
    (G : TypedTriangle.Host V I) (FTypes : Set (Multiset I))
    (size : C → ℝ) (types : List (PlacementDemand cell))
    (used : Finset (Sym2 V)) (E F q : ℕ) {W m₀ b₀ A δ ε : ℝ}
    (hUsed : ∀ u v, placementDirectedDegree cell used u v ≤ E+F)
    (hOrder : types.Pairwise (fun P T => P.count ≤ T.count)) (hLen : types.length ≤ q)
    (hAllow : ∀ P ∈ types, P.Allows G FTypes)
    (hSize : ∀ x, m₀ ≤ size x) (hm₀ : 0 < m₀) (hW : 0 ≤ W) (hA : 0 < A) (hb₀ : 0 < b₀)
    (hGap : (E : ℝ) ≤ ε*m₀)
    (hLarge : ∀ P ∈ types, A*(E+1) ≤ (P.count : ℝ) ∧ b₀ ≤ (P.count : ℝ))
    (hWidth : ∀ P ∈ types, ∀ u, P.Contains (cell u) → (P.degree u : ℝ) ≤ (P.count : ℝ)/size (cell u)+W)
    (hThin : ∀ P ∈ types, ∀ x y, P.Contains x → P.Contains y → x ≠ y → (P.count : ℝ)/(size x*size y) ≤ δ)
    (hSmall : 1/m₀+W/b₀ +
      2*(2*(ε+F/m₀) + 2*(W/A+W*F/b₀) + (4*(q : ℝ)+2)*(δ+2*(W/m₀)+W^2/b₀)) < 1) :
    ∃ pieces : List (Finset (Finset V)),
      List.Forall₂ (fun P D => P.Realizes G FTypes D) types pieces ∧
      pieces.Pairwise (fun D E' => Disjoint (D.biUnion TypedTriangle.triEdges) (E'.biUnion TypedTriangle.triEdges)) ∧
      (∀ D ∈ pieces, Disjoint (D.biUnion TypedTriangle.triEdges) used) ∧
      ∀ u v, placementDirectedDegree cell (used ∪ placementEdgeUnion pieces) u v ≤
        E+F + placementLoadSum types u v := by
  have hpos (x : C) : 0 < size x := hm₀.trans_le (hSize x)
  have hMono (x : C) : Monotone (fun p => placementProfileCap size W p x) := by
    intro p q h
    apply Nat.floor_mono
    exact add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (hpos x).le) le_rfl
  have hWidths (P : PlacementDemand cell) (hP : P ∈ types) (u : V) :
      P.degree u ≤ placementProfileCap size W P.count (cell u) := by
    by_cases hDir : P.Contains (cell u)
    · exact Nat.le_floor (hWidth P hP u hDir)
    · have hx : P.first u = 0 := Nat.eq_zero_of_not_pos (fun h => hDir (Or.inl (P.firstSupport u h).symm))
      have hy : P.second u = 0 := Nat.eq_zero_of_not_pos (fun h => hDir (Or.inr (Or.inl (P.secondSupport u h).symm)))
      have hz : P.third u = 0 := Nat.eq_zero_of_not_pos (fun h => hDir (Or.inr (Or.inr (P.thirdSupport u h).symm)))
      simp [PlacementDemand.degree,hx,hy,hz]
  have hCost (P : PlacementDemand cell) (hP : P ∈ types)
      (a b c : C) (ha : P.Contains a) (hb : P.Contains b) (hc : P.Contains c)
      (hab : a ≠ b) (hac : a ≠ c) :
      placementCountCost (placementProfileCap size W P.count) (E+F) q a b c < P.count := by
    have hp : 0 < P.count := by exact_mod_cast hb₀.trans_le (hLarge P hP).2
    apply placement_count_cost_of_relative size W P.count (E+F) q a b c hp hW (hpos a) (hpos b) (hpos c)
    rw [Nat.cast_add]
    exact (placement_relative_cost_bound hm₀ (hSize a) (hSize b) (hSize c) hW
      (Nat.cast_nonneg E) (Nat.cast_nonneg F) (Nat.cast_nonneg q) hA hb₀ (hLarge P hP).2
      (hLarge P hP).1 hGap (hThin P hP a b ha hb hab) (hThin P hP a c ha hc hac)).trans_lt hSmall
  exact placement_pack_by_count G FTypes (placementProfileCap size W) (E+F) q types used
    hUsed hOrder hLen hMono hAllow hWidths (fun P hP =>
      ⟨hCost P hP P.x P.y P.z (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) P.xy P.xz,
        hCost P hP P.y P.x P.z (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) P.xy.symm P.yz⟩)

#print axioms placement_choose_scale_budget
#print axioms placement_pack_by_density_budget

#print axioms placement_relative_cost
#print axioms placement_count_cost_of_relative
#print axioms placement_relative_cost_bound

end DLP.PaperC
