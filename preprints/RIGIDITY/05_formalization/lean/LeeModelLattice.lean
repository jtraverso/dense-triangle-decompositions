import LeeModelGeometry
import LeeBoundaryCore
import LeeModelIncidence

namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle SlackTransfer.LeeFamily
open scoped Classical BigOperators

noncomputable section

namespace LeeBlockLabels

variable {V : Type} [Fintype V] {t r : ℕ} (L : LeeBlockLabels V t)

private theorem colour_common (h : L.Balanced r) (ht : 5 ≤ t) (hr : 0 < r)
    (i : Fin 4) (S : Finset V) (hS : S.card ≤ 4) :
    ∃ v, L.colour v = i ∧ ∀ u ∈ S, L.graph.Adj u v := by
  have hc := L.colourCandidates_card_ge h i S ∅
  have hmul := Nat.mul_le_mul_right r hS
  have htr := Nat.mul_le_mul_right r ht
  have hpos : 0 < (L.colourCandidates i S ∅).card := by
    simp only [card_empty,Nat.sub_zero] at hc
    omega
  obtain ⟨v,hv⟩ := card_pos.mp hpos
  obtain ⟨hi,ha,_⟩ := L.mem_colourCandidates.mp hv
  exact ⟨v,hi,ha⟩

private theorem colour_common_two (h : L.Balanced r) (ht : 5 ≤ t) (hr : 0 < r)
    (i : Fin 4) (u v : V) :
    ∃ w, L.colour w = i ∧ L.graph.Adj u w ∧ L.graph.Adj v w := by
  have hc : ({u,v} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨w,hi,hw⟩ := L.colour_common h ht hr i {u,v} (hc.trans (by decide))
  exact ⟨w,hi,hw u (by simp),hw v (by simp)⟩

private theorem four_common_in_colour (h : L.Balanced r) (ht : 5 ≤ t) (hr : 0 < r)
    (i : Fin 4) (u v x y : V) :
    ∃ z, L.colour z = i ∧ L.graph.Adj u z ∧ L.graph.Adj v z ∧ L.graph.Adj x z ∧ L.graph.Adj y z := by
  have hp : ({x,y} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hc : ({u,v,x,y} : Finset V).card ≤ 4 := by
    calc
      _ ≤ ({v,x,y} : Finset V).card + 1 := card_insert_le _ _
      _ ≤ ({x,y} : Finset V).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) _
      _ ≤ 4 := by omega
  obtain ⟨z,hi,hz⟩ := L.colour_common h ht hr i {u,v,x,y} hc
  exact ⟨z,hi,hz u (by simp),hz v (by simp),hz x (by simp),hz y (by simp)⟩

set_option maxHeartbeats 2300000 in
/-- An annihilator of the permitted faces is a sum of vertex terms of
order two and a symmetric term depending only on the edge's colors. -/
theorem annihilator_normal_form {A : Type} [AddCommGroup A] (h : L.Balanced r)
    (ht : 5 ≤ t) (hr : 0 < r) (w : V → V → A)
    (hsymm : ∀ u v, L.graph.Adj u v → w u v = w v u)
    (hzero : ∀ x y z, L.graph.Adj x y → L.graph.Adj x z → L.graph.Adj y z →
      color (L.colour x)+color (L.colour y)+color (L.colour z) ≠ 0 →
      w x y+w x z+w y z=0) :
    ∃ (p : V → A) (a : Fin 4 → Fin 4 → A),
      (∀ u, (2 : ℕ) • p u = 0) ∧ (∀ i j, a i j = a j i) ∧
      ∀ u v, L.graph.Adj u v → w u v = p u+p v+a (L.colour u) (L.colour v) := by
  let allowed (u v z : V) :=
    L.graph.Adj u v ∧ L.graph.Adj u z ∧ L.graph.Adj v z ∧
      color (L.colour u)+color (L.colour v)+color (L.colour z) ≠ 0
  have hzero' (u v z : V) (hz : allowed u v z) : w u v+w u z+w v z=0 :=
    hzero u v z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have hchoose (u v : V) : ∃ z, L.graph.Adj u z ∧ L.graph.Adj v z := by
    obtain ⟨z,_,h₁,h₂⟩ := L.colour_common_two h ht hr 0 u v
    exact ⟨z,h₁,h₂⟩
  let d (u v : V) := w u (hchoose u v).choose - w v (hchoose u v).choose
  have htwo (x y : V) (hc : L.colour x = L.colour y) {u : V}
      (hxu : L.graph.Adj x u) (hyu : L.graph.Adj y u) :
      d x y = w x u-w y u ∧ (2 : ℕ) • d x y = 0 := by
    let common := fun v => L.graph.Adj x v ∧ L.graph.Adj y v
    have hlink {u v} (hu : common u) (hv : common v) :
        ∃ z, common z ∧ allowed x u z ∧ allowed y u z ∧ allowed x v z ∧ allowed y v z := by
      have hcols : ∀ i j k : Fin 4, ∃ l : Fin 4,
          color i+color j+color l ≠ 0 ∧ color i+color k+color l ≠ 0 := by decide
      obtain ⟨i,hi,hj⟩ := hcols (L.colour x) (L.colour u) (L.colour v)
      obtain ⟨z,hz,hxz,hyz,huz,hvz⟩ := L.four_common_in_colour h ht hr i x y u v
      exact ⟨z,⟨hxz,hyz⟩,⟨hu.1,hxz,huz,by simpa [hz] using hi⟩,
        ⟨hu.2,hyz,huz,by simpa [← hc,hz] using hi⟩,
        ⟨hv.1,hxz,hvz,by simpa [hz] using hj⟩,
        ⟨hv.2,hyz,hvz,by simpa [← hc,hz] using hj⟩⟩
    exact common_link_annihilator_diff allowed w x y common hzero' hlink
      (hchoose x y).choose_spec ⟨hxu,hyu⟩
  have hclass (i : Fin 4) : ∃ x, L.colour x = i := by
    obtain ⟨v,hv,_⟩ := L.colour_common h ht hr i ∅ (by simp)
    exact ⟨v,hv⟩
  let ref (i : Fin 4) := (hclass i).choose
  have href (i : Fin 4) : L.colour (ref i) = i := (hclass i).choose_spec
  let p (x : V) := d x (ref (L.colour x))
  have hp (x : V) : (2 : ℕ) • p x = 0 :=
    (htwo x _ (href _).symm (hchoose x _).choose_spec.1 (hchoose x _).choose_spec.2).2
  let w' (u v : V) := w u v - p u - p v
  have hsymm' {u v : V} (ha : L.graph.Adj u v) : w' u v = w' v u := by
    dsimp [w']
    rw [hsymm u v ha]
    abel
  have hReplace {x y u : V} (hc : L.colour x = L.colour y)
      (hxu : L.graph.Adj x u) (hyu : L.graph.Adj y u) : w' x u = w' y u := by
    let a := ref (L.colour x)
    obtain ⟨z,_,hxz,hyz,haz,_⟩ := L.four_common_in_colour h ht hr 0 x y a a
    have hx : p x = w x z - w a z := (htwo x a (href _).symm hxz haz).1
    have hy : p y = w y z - w a z := by
      change d y (ref (L.colour y)) = _
      rw [← hc]
      exact (htwo y a (hc.symm.trans (href _).symm) hyz haz).1
    have hd := ((htwo x y hc hxu hyu).1).symm.trans (htwo x y hc hxz hyz).1
    change w x u-p x-p u = w y u-p y-p u
    rw [hx,hy]
    have hrew : w x u = (w x z-w y z)+w y u := by
      rw [← hd]
      abel
    rw [hrew]
    abel
  have hrep (i j : Fin 4) : ∃ v, L.colour v = j ∧ L.graph.Adj (ref i) v := by
    obtain ⟨z,hz,hz',_⟩ := L.colour_common_two h ht hr j (ref i) (ref i)
    exact ⟨z,hz,hz'⟩
  let right (i j : Fin 4) := (hrep i j).choose
  have hright (i j : Fin 4) : L.colour (right i j) = j ∧ L.graph.Adj (ref i) (right i j) :=
    (hrep i j).choose_spec
  let a (i j : Fin 4) := w' (ref i) (right i j)
  have hpair (x y : V) (hxy : L.graph.Adj x y) : w' x y = a (L.colour x) (L.colour y) := by
    let i := L.colour x
    let j := L.colour y
    obtain ⟨z,hz,hxz,hrz⟩ := L.colour_common_two h ht hr j x (ref i)
    calc
      _ = w' y x := hsymm' hxy
      _ = w' z x := hReplace hz.symm hxy.symm hxz.symm
      _ = w' x z := hsymm' hxz.symm
      _ = w' (ref i) z := hReplace (href i).symm hxz hrz
      _ = w' z (ref i) := hsymm' hrz
      _ = w' (right i j) (ref i) := hReplace (hz.trans (hright i j).1.symm) hrz.symm (hright i j).2.symm
      _ = _ := hsymm' (hright i j).2.symm
  refine ⟨p,a,hp,?_,?_⟩
  · intro i j
    change w' (ref i) (right i j) = a j i
    rw [hsymm' (hright i j).2,hpair _ _ (hright i j).2.symm,(hright i j).1,href]
  · intro u v huv
    have he := hpair u v huv
    change w u v - p u - p v = _ at he
    rw [← he]
    abel

/-- The sum of the color coefficients in the proportions of the model is
four times a single coefficient of order dividing six. -/
theorem annihilator_color_charge {A : Type} [AddCommGroup A] (h : L.Balanced r)
    (ht : 5 ≤ t) (hr : 0 < r) (w : V → V → A)
    (hzero : ∀ x y z, L.graph.Adj x y → L.graph.Adj x z → L.graph.Adj y z →
      color (L.colour x)+color (L.colour y)+color (L.colour z) ≠ 0 →
      w x y+w x z+w y z=0)
    (p : V → A) (a : Fin 4 → Fin 4 → A) (hp : ∀ u, (2 : ℕ) • p u = 0)
    (ha : ∀ i j, a i j = a j i)
    (hw : ∀ u v, L.graph.Adj u v → w u v = p u+p v+a (L.colour u) (L.colour v)) :
    a 0 0 + a 1 1 + a 2 2 + a 3 3 + (2 : ℕ) •
      (a 0 1 + a 0 2 + a 0 3 + a 1 2 + a 1 3 + a 2 3) = (4 : ℕ) • a 0 0 ∧
    (6 : ℕ) • a 0 0 = 0 := by
  have htype (i j k : Fin 4) (hc : color i+color j+color k ≠ 0) :
      a i j + a i k + a j k = 0 := by
    obtain ⟨x,hx,_⟩ := L.colour_common h ht hr i ∅ (by simp)
    obtain ⟨y,hy,hxy,_⟩ := L.colour_common_two h ht hr j x x
    obtain ⟨z,hz,hxz,hyz⟩ := L.colour_common_two h ht hr k x y
    have hsum := hzero x y z hxy hxz hyz (by simpa [hx,hy,hz] using hc)
    rw [hw x y hxy,hw x z hxz,hw y z hyz,hx,hy,hz] at hsum
    have he : (p x + p y + a i j) + (p x + p z + a i k) + (p y + p z + a j k) =
        (2 : ℕ) • p x + (2 : ℕ) • p y + (2 : ℕ) • p z + (a i j + a i k + a j k) := by
      abel
    simpa only [he,hp,zero_add] using hsum
  have hb (i : Fin 4) (hi : color 0 + color 0 + color i ≠ 0) :
      (2 : ℕ) • a 0 i = -a 0 0 := by
    have he := htype 0 0 i hi
    apply eq_neg_of_add_eq_zero_left
    calc
      (2 : ℕ) • a 0 i + a 0 0 = a 0 0 + a 0 i + a 0 i := by abel
      _ = 0 := he
  have hd (i j : Fin 4) (hij : color 0 + color i + color j ≠ 0) :
      a i j = -a 0 i - a 0 j := by
    have hsum := htype 0 i j hij
    have he := eq_neg_of_add_eq_zero_right hsum
    rw [he]
    abel
  have hrepeat (i j : Fin 4) (hij : color i + color i + color j ≠ 0) :
      a i i + (2 : ℕ) • a i j = 0 := by
    rw [two_nsmul,← add_assoc]
    exact htype i i j hij
  refine lee_charge_sum _ _ _ _ _ _ _ _ _ _
    (hb 1 (by decide)) (hb 2 (by decide)) (hb 3 (by decide))
    (hd 1 2 (by decide)) (hd 1 3 (by decide)) (hd 2 3 (by decide)) ?_
    (hrepeat 1 2 (by decide)) ?_ ?_
  · simpa only [show (3 : ℕ) • a 1 1 = a 1 1 + a 1 1 + a 1 1 by abel] using
      htype 1 1 1 (by decide)
  · rw [ha 1 2]
    exact hrepeat 2 1 (by decide)
  · rw [ha 1 3]
    exact hrepeat 3 1 (by decide)

private theorem vertex_charge_zero {A : Type} [AddCommGroup A] (h : L.Balanced r)
    (ht : 1 ≤ t) (p : V → A) (hp : ∀ u, (2 : ℕ) • p u = 0) :
    (∑ e ∈ L.graph.edgeFinset, ∑ u ∈ e.toFinset, p u) = 0 := by
  calc
    _ = ∑ e ∈ L.graph.edgeFinset, ∑ u, if u ∈ e then p u else 0 := by
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter]
      congr 1
      ext u
      simp [Sym2.mem_toFinset]
    _ = ∑ u, (L.graph.degree u) • p u := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter,← L.graph.incidenceFinset_eq_filter,sum_const,L.graph.card_incidenceFinset_eq_degree]
    _ = 0 := by
      apply sum_eq_zero
      intro u _
      rw [L.degree_of_balanced h ht,show 4*r*(t-1) = 2*(2*r*(t-1)) by ring,mul_nsmul,hp,nsmul_zero]

private theorem colour_charge_total {A : Type} [AddCommGroup A] (h : L.Balanced r)
    (a : Fin 4 → Fin 4 → A) (ha : ∀ i j, a i j = a j i) :
    let c := Sym2.lift ⟨a,ha⟩
    let b := (L.colourEdges 0 0).card
    (∑ e ∈ L.graph.edgeFinset, c (Sym2.map L.colour e)) =
      b • (a 0 0 + a 1 1 + a 2 2 + a 3 3 + (2 : ℕ) •
        (a 0 1 + a 0 2 + a 0 3 + a 1 2 + a 1 3 + a 2 3)) := by
  classical
  intro c b
  have h0 : 2*b = r^2*t*(t-1) := by simpa [b] using L.twice_colourEdges_card h 0 0
  have hdiag (i : Fin 4) : (L.colourEdges i i).card = b := by
    have hh : 2*(L.colourEdges i i).card = r^2*t*(t-1) := by
      simpa using L.twice_colourEdges_card h i i
    rw [← h0] at hh
    omega
  have hcross (i j : Fin 4) (hij : i ≠ j) : (L.colourEdges i j).card = 2*b := by
    have hh := L.twice_colourEdges_card h i j
    rw [ite_eq_right hij,← h0] at hh
    omega
  have hDiag (i : Fin 4) :
      (L.graph.edgeFinset.filter (fun e => Sym2.map L.colour e = s(i,i))).card = b := hdiag i
  have hCross (i j : Fin 4) (hij : i ≠ j) :
      (L.graph.edgeFinset.filter (fun e => Sym2.map L.colour e = s(i,j))).card = 2*b := hcross i j hij
  have he : (univ : Finset (Sym2 (Fin 4))) =
      {s(0,0),s(1,1),s(2,2),s(3,3),s(0,1),s(0,2),s(0,3),s(1,2),s(1,3),s(2,3)} := by
    ext e
    obtain ⟨i,j⟩ := e
    fin_cases i <;> fin_cases j <;> decide
  rw [← sum_fiberwise_of_maps_to' (s := L.graph.edgeFinset)
    (t := (univ : Finset (Sym2 (Fin 4)))) (g := Sym2.map L.colour)
    (fun _ _ => mem_univ _) c]
  rw [he]
  simp [c,hDiag,hCross,mul_nsmul,two_nsmul]
  <;> abel

/-- The full edge vector of a balanced Lee model is physical whenever
the model satisfies the numerical three-divisibility condition. -/
theorem isPhysical_of_three_dvd (h : L.Balanced r) (ht : 5 ≤ t) (hr : 0 < r)
    (h3 : 3 ∣ r^2*t*(t-1)) :
    IsPhysical L.typedHost leeModelTypes (edges L.typedHost) := by
  let M := lattice L.typedHost leeModelTypes
  let f := M.mkQ
  let w (u v : V) := f (Trades.edgeVector u v)
  have hsymm (u v : V) (_ : L.graph.Adj u v) : w u v = w v u := by
    unfold w Trades.edgeVector
    rw [Sym2.eq_swap (a := u) (b := v)]
  have hzero (x y z : V) (hxy : L.graph.Adj x y) (hxz : L.graph.Adj x z) (hyz : L.graph.Adj y z)
      (hc : color (L.colour x) + color (L.colour y) + color (L.colour z) ≠ 0) :
      w x y + w x z + w y z = 0 := by
    have hm : Trades.triangleVector x y z ∈ M :=
      Submodule.subset_span ⟨{x,y,z},L.allowed_triple hxy hxz hyz hc,rfl⟩
    have hf : f (Trades.triangleVector x y z) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hm
    rw [Trades.triangleVector_eq hxy.ne hxz.ne hyz.ne,map_add,map_add] at hf
    exact hf
  obtain ⟨p,a,hp,ha,hw⟩ := L.annihilator_normal_form h ht hr w hsymm hzero
  obtain ⟨hcharge,hkill⟩ := L.annihilator_color_charge h ht hr w hzero p a hp ha hw
  let c := Sym2.lift ⟨a,ha⟩
  let b := (L.colourEdges 0 0).card
  have htotal := L.colour_charge_total h a ha
  change (∑ e ∈ L.graph.edgeFinset, c (Sym2.map L.colour e)) = _ at htotal
  rw [hcharge] at htotal
  have hb : 2*b = r^2*t*(t-1) := by
    simpa [b] using L.twice_colourEdges_card h 0 0
  have hb3 : 3 ∣ b := by
    obtain ⟨q,hq⟩ := h3
    omega
  obtain ⟨k,hk⟩ := hb3
  have hk' : b • ((4 : ℕ) • a 0 0) = 0 := by
    rw [← mul_nsmul,hk,show 4*(3*k) = 6*(2*k) by ring,mul_nsmul,hkill,nsmul_zero]
  have hv : ind (edges L.typedHost) = ∑ e ∈ L.graph.edgeFinset, ind {e} := by
    rw [L.typed_edges_eq]
    funext e
    simp [ind,Finset.sum_apply,eq_comm (a := e)]
  apply (Submodule.Quotient.mk_eq_zero M).mp
  change f (ind (edges L.typedHost)) = 0
  rw [hv,map_sum]
  have hpoint (e : Sym2 V) (he : e ∈ L.graph.edgeFinset) :
      f (ind {e}) = (∑ u ∈ e.toFinset, p u) + c (Sym2.map L.colour e) := by
    obtain ⟨u,v⟩ := e
    have huv : L.graph.Adj u v := mem_edgeFinset.mp he
    rw [Sym2.toFinset_mk_eq,sum_insert (by simpa using huv.ne),sum_singleton]
    exact hw u v huv
  rw [sum_congr rfl hpoint,sum_add_distrib,L.vertex_charge_zero h (by omega) p hp,zero_add,
    htotal,hk']

end LeeBlockLabels

#print axioms LeeBlockLabels.annihilator_normal_form
#print axioms LeeBlockLabels.annihilator_color_charge
#print axioms LeeBlockLabels.isPhysical_of_three_dvd

end
end DLP.PaperC
