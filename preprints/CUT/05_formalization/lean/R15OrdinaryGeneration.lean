module

public import R15CorrectedCycleLift
public import F07BinaryLattice

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

theorem edge_indicator_mass (S : Finset (Sym2 V)) :
    (∑ e, TypedTriangle.ind S e) = (S.card : ℤ) := by
  have h : (univ : Finset (Sym2 V)).filter (· ∈ S) = S := by ext e; simp
  calc
    _ = ∑ _e ∈ (univ : Finset (Sym2 V)).filter (· ∈ S), (1 : ℤ) := by
      simp only [sum_filter,TypedTriangle.ind]
    _ = _ := by simp [h]

private theorem binary_vector_unique {G : SimpleGraph V} (root : V) (p : V → V)
    (hp : ∀ w ≠ root, p (p w) = root)
    (b c : Sym2 V → ZMod 2) (hb : parityIncidence b = 0) (hc : parityIncidence c = 0)
    (hsb : ∀ j ∉ G.edgeSet, b j = 0) (hsc : ∀ j ∉ G.edgeSet, c j = 0)
    (hcoords : ∀ j ∈ nonParentEdges G root p, b j = c j) : b = c := by
  apply sub_eq_zero.mp
  apply parityIncidence_parent_kernel root p hp
  · rw [map_sub,hb,hc]
    exact sub_self _
  · intro j hj
    change b j-c j ≠ 0 at hj
    have he : j ∈ G.edgeSet := by
      by_contra hn
      exact hj (by rw [hsb j hn,hsc j hn]; exact sub_self _)
    by_contra hn
    have hN : j ∈ nonParentEdges G root p := mem_filter.mpr ⟨mem_edgeFinset.mpr he,hn⟩
    exact hj (sub_eq_zero.mpr (hcoords j hN))

private theorem corrected_cycle_data (C : Complex V)
    (e₀ : ↥C.graph.edgeFinset) {a : V} (q : C.graph.Walk a a)
    (hq : q.IsCycle) :
    ∃ H : Sym2 V → ℤ, H = (fun j => TypedTriangle.ind q.edges.toFinset j +
      (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j) ∧
      (∀ j ∉ C.graph.edgeSet, H j = 0) ∧ (3 : ℤ) ∣ (∑ j, H j) ∧
      ∀ j, (H j : ZMod 2) = if j ∈ q.edges then 1 else 0 := by
  let H := fun j => TypedTriangle.ind q.edges.toFinset j +
    (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j
  refine ⟨H,rfl,?_,?_,?_⟩
  · intro j hj
    exact short_cycle_correction_zero_off_host C q e₀ j (by simpa using hj)
  · have hmass : (∑ j, H j) = q.length + 2*(q.length % 3 : ℕ) := by
      dsimp only [H]
      rw [sum_add_distrib,← mul_sum,edge_indicator_mass,edge_indicator_mass,card_singleton,
        Nat.cast_one,mul_one,List.toFinset_card_of_nodup hq.isTrail.edges_nodup,Walk.length_edges]
    rw [hmass]
    omega
  · intro j
    simp only [H,Int.cast_add,Int.cast_mul,Int.cast_ofNat,show (2 : ZMod 2) = 0 by decide,
      zero_mul,add_zero,TypedTriangle.ind,List.mem_toFinset]
    split <;> simp

/-- The corrected fundamental cycles remove all odd coordinates from an
arithmetic vector. Their integral coefficients are its own non-parent
coordinates, so their absolute sum is bounded by the edge norm. -/
theorem fixed_ordinary_arithmetic_remainder (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order)
    (e₀ : ↥C.graph.edgeFinset) :
    ∃ (N : Finset (Sym2 V)) (H : Sym2 V → Sym2 V → ℤ),
      (∀ e ∈ N, ∃ a : V, ∃ q : C.graph.Walk a a, q.IsCycle ∧ q.length ≤ 5 ∧
        H e = (fun j => TypedTriangle.ind q.edges.toFinset j +
          (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j)) ∧
      ∀ f : Sym2 V → ℤ, OrdinaryArithmetic C.graph f →
        let x := ∑ e ∈ N, f e • H e
        (∀ j, j ∉ C.graph.edgeFinset → (f-x) j = 0) ∧
          (∀ j, (2 : ℤ) ∣ (f-x) j) ∧ (3 : ℤ) ∣ ∑ j, (f-x) j := by
  have hV : Nonempty V := Sym2.inductionOn e₀.val (fun u _ => ⟨u⟩)
  let root := Classical.choice hV
  obtain ⟨p,hroot,hp⟩ := depth_two_parent_map C hdegree (by linarith) root
  let N := nonParentEdges C.graph root p
  have hdata (e) (he : e ∈ N) :
      ∃ H : Sym2 V → ℤ,
        (∃ a : V, ∃ q : C.graph.Walk a a, q.IsCycle ∧ q.length ≤ 5 ∧
          H = (fun j => TypedTriangle.ind q.edges.toFinset j +
            (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j)) ∧
        (∀ j ∉ C.graph.edgeSet, H j = 0) ∧ (3 : ℤ) ∣ (∑ j, H j) ∧
        parityIncidence (fun j => (H j : ZMod 2)) = 0 ∧
        ∀ j ∈ N, (H j : ZMod 2) = if j = e then 1 else 0 := by
    obtain ⟨a,q,hq,hlen,hcoord⟩ := nonParent_cycle_walk root p hroot hp e he
    obtain ⟨H,hEq,hHs,hHm,hpar⟩ := corrected_cycle_data C e₀ q hq
    refine ⟨H,⟨a,q,hq,hlen,hEq⟩,hHs,hHm,?_,?_⟩
    · have heq : (fun j => (H j : ZMod 2)) = fun j => if j ∈ q.edges then 1 else 0 :=
        funext hpar
      rw [heq]
      exact cycle_indicator_parity q hq
    · intro j hj
      rw [hpar]
      by_cases h : j = e
      · rw [ite_eq_left h,ite_eq_left ((hcoord j hj).mpr h)]
      · rw [ite_eq_right h,ite_eq_right ((hcoord j hj).not.mpr h)]
  let H (e : Sym2 V) := if he : e ∈ N then Classical.choose (hdata e he) else 0
  have hH (e) (he : e ∈ N) := Classical.choose_spec (hdata e he)
  have hchoice (e) (he : e ∈ N) : H e = Classical.choose (hdata e he) := by
    simp only [H,dite_eq_left he]
  refine ⟨N,H,?_,?_⟩
  · intro e he
    rw [hchoice e he]
    exact (hH e he).1
  intro f hf
  let b : Sym2 V → ZMod 2 := fun j => f j
  have hb : parityIncidence b = 0 := by
    ext v
    change (∑ j : Sym2 V, if v ∈ j then (f j : ZMod 2) else 0) = 0
    have hd : (2 : ℤ) ∣ signedEdgeDegree f v := even_iff_two_dvd.mp (hf.2.1 v)
    have hcast : (∑ j : Sym2 V, if v ∈ j then (f j : ZMod 2) else 0) =
        (signedEdgeDegree f v : ZMod 2) := by
      rw [signedEdgeDegree,Int.cast_sum]
      exact sum_congr rfl (fun j _ => by split <;> simp_all)
    exact hcast.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd)
  let x := ∑ e ∈ N, f e • H e
  have hx_apply (j : Sym2 V) : x j = ∑ e ∈ N, f e*H e j := by
    simp only [x,Finset.sum_apply]
    exact sum_congr rfl (fun e _ => by simp [Pi.smul_apply])
  have hx0 (j : Sym2 V) (hj : j ∉ C.graph.edgeSet) : x j = 0 := by
    rw [hx_apply]
    apply sum_eq_zero
    intro e he
    rw [hchoice e he,(hH e he).2.1 j hj,mul_zero]
  let c : Sym2 V → ZMod 2 := fun j => x j
  have hcast : c = ∑ e ∈ N, (f e : ZMod 2) • (fun j => (H e j : ZMod 2)) := by
    funext j
    simp only [c,hx_apply,Finset.sum_apply,Pi.smul_apply,Int.cast_sum,Int.cast_mul,
      smul_eq_mul]
  have hc : parityIncidence c = 0 := by
    rw [hcast,map_sum]
    apply sum_eq_zero
    intro e he
    rw [map_smul,hchoice e he,(hH e he).2.2.2.1,smul_zero]
  have hcoord (j) (hj : j ∈ N) : c j = b j := by
    rw [hcast]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    calc
      _ = ∑ e ∈ N, if e = j then (f e : ZMod 2) else 0 := by
        apply sum_congr rfl
        intro e he
        rw [hchoice e he,(hH e he).2.2.2.2 j hj]
        by_cases hh : e = j
        · subst e; simp
        · simp [hh,Ne.symm hh]
      _ = b j := by simp [hj,b]
  have hbc := binary_vector_unique root p (fun w hw => (hp w hw).2)
    b c hb hc (fun j hj => by simp [b,hf.1 j hj]) (fun j hj => by simp [c,hx0 j hj])
    (fun j hj => (hcoord j hj).symm)
  have hxmass : (3 : ℤ) ∣ (∑ j, x j) := by
    have hsum : (∑ j, x j) = ∑ e ∈ N, f e*(∑ j, H e j) := by
      simp only [hx_apply]
      rw [sum_comm]
      simp only [mul_sum]
    rw [hsum]
    exact dvd_sum (fun e he => by
      rw [hchoice e he]
      exact dvd_mul_of_dvd_right (hH e he).2.2.1 _)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    change f j-x j = 0
    rw [hf.1 j (by simpa using hj),hx0 j (by simpa using hj)]
    exact sub_self _
  · intro j
    change (2 : ℤ) ∣ f j-x j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (congrFun hbc j)
  · change (3 : ℤ) ∣ ∑ j, (f j-x j)
    rw [sum_sub_distrib f x]
    exact dvd_sub hf.2.2 hxmass

theorem ordinary_arithmetic_remainder (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order)
    (e₀ : ↥C.graph.edgeFinset) (f : Sym2 V → ℤ)
    (hf : OrdinaryArithmetic C.graph f) :
    ∃ (N : Finset (Sym2 V)) (H : Sym2 V → Sym2 V → ℤ),
      (∀ e ∈ N, ∃ a : V, ∃ q : C.graph.Walk a a, q.IsCycle ∧ q.length ≤ 5 ∧
        H e = (fun j => TypedTriangle.ind q.edges.toFinset j +
          (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀.val} j)) ∧
      let x := ∑ e ∈ N, f e • H e
      (∀ j, j ∉ C.graph.edgeFinset → (f-x) j = 0) ∧
        (∀ j, (2 : ℤ) ∣ (f-x) j) ∧ (3 : ℤ) ∣ ∑ j, (f-x) j := by
  obtain ⟨N,H,hH,hr⟩ := fixed_ordinary_arithmetic_remainder C hdegree hspace e₀
  exact ⟨N,H,hH,hr f hf⟩

/-- The ordinary triangle incidence generates every arithmetically
divisible physical vector in the high minimum degree skeleton. -/
theorem ordinary_arithmetic_mem (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order)
    (e₀ : ↥C.graph.edgeFinset) (f : Sym2 V → ℤ)
    (hf : OrdinaryArithmetic C.graph f) :
    f ∈ Trades.faceLattice (C.graph.cliqueFinset 3) := by
  obtain ⟨N,H,hH,hSupp,hEven,hMass⟩ := ordinary_arithmetic_remainder C hdegree hspace e₀ f hf
  let L := Trades.faceLattice (C.graph.cliqueFinset 3)
  let x := ∑ e ∈ N, f e • H e
  have hx : x ∈ L := L.sum_mem (fun e he => L.smul_mem (f e) (by
    obtain ⟨a,q,hq,hlen,hEq⟩ := hH e he
    rw [hEq]
    exact short_cycle_corrected_mem C hdegree hspace q hq hlen e₀))
  have hres : f-x ∈ L :=
    supported_even_lattice_mem C hdegree (by linarith) e₀ (f-x) hSupp hEven hMass
  have hfinal := L.add_mem hres hx
  rwa [sub_add_cancel] at hfinal

end
end DLP.Round15

#print axioms DLP.Round15.fixed_ordinary_arithmetic_remainder
#print axioms DLP.Round15.ordinary_arithmetic_remainder
#print axioms DLP.Round15.ordinary_arithmetic_mem
