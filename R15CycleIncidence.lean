module

public import R15TreeIncidence
public import R15ShortCycles
public import R15OrdinaryLattice

@[expose] public section

noncomputable section
namespace DLP.Round15
open Finset Classical SimpleGraph

private theorem trail_incidence_sum {V : Type*} {G : SimpleGraph V} {u v : V}
    (q : G.Walk u v) (hq : q.IsTrail) (x : V) :
    (∑ e ∈ q.edges.toFinset, if x ∈ e then (1 : ZMod 2) else 0) =
      (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  induction q with
  | @nil a =>
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases hx : x = a <;> simp [hx, h]
  | @cons a b c hab q ih =>
    obtain ⟨htrail,hfresh⟩ := (Walk.isTrail_cons hab q).mp hq
    rw [Walk.edges_cons,List.toFinset_cons,sum_insert (by simpa using hfresh),ih htrail]
    simp only [Sym2.mem_iff]
    by_cases ha : x = a
    · simp [ha, hab.ne]
    · by_cases hb : x = b
      · have hba := hab.symm.ne
        simp only [hb,hba, or_true, ite_true, ite_false]
        have h : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [← add_assoc,h,zero_add]
      · simp [ha,hb]

/-- The binary edge indicator of a simple cycle has zero vertex incidence. -/
theorem cycle_indicator_parity {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} (q : G.Walk u u) (hq : q.IsCycle) :
    parityIncidence (fun e => if e ∈ q.edges then 1 else 0) = 0 := by
  ext x
  change (∑ e : Sym2 V, if x ∈ e then (if e ∈ q.edges then 1 else 0) else 0) = 0
  have h := trail_incidence_sum q hq.isTrail x
  have he : (∑ e ∈ q.edges.toFinset, if x ∈ e then (1 : ZMod 2) else 0) =
      ∑ e : Sym2 V, if x ∈ e then (if e ∈ q.edges then 1 else 0) else 0 := by
    classical
    calc
      _ = ∑ e ∈ q.edges.toFinset, if x ∈ e then (if e ∈ q.edges then (1 : ZMod 2) else 0) else 0 := by
        apply sum_congr rfl
        intro e he
        simp only [ite_eq_left (List.mem_toFinset.mp he)]
      _ = _ := by
        apply sum_subset (subset_univ _)
        intro e _ he
        have hne : e ∉ q.edges := by simpa using he
        by_cases hx : x ∈ e <;> simp [hx,hne]
  rw [← he,h]
  have hone : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hx : x = u <;> simp [hx, hone]

/-- The non-parent edges of the host, indexed without orientation. -/
def nonParentEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (root : V) (p : V → V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ¬ ∃ w ≠ root, s(w,p w) = e

/-- A fundamental cycle contains exactly its own edge among the non-parent edges. -/
theorem nonParent_cycle_walk {V : Type*} [Fintype V] {G : SimpleGraph V}
    (root : V) (p : V → V) (hroot : p root = root)
    (hp : ∀ w ≠ root, G.Adj w (p w) ∧ p (p w) = root)
    (e : Sym2 V) (he : e ∈ nonParentEdges G root p) :
    ∃ a : V, ∃ r : G.Walk a a, r.IsCycle ∧ r.length ≤ 5 ∧
      ∀ j ∈ nonParentEdges G root p, j ∈ r.edges ↔ j = e := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨heG,heN⟩ := mem_filter.mp he
    have huv : G.Adj u v := mem_edgeFinset.mp heG
    have hup : p u ≠ v := by
      intro huv'
      by_cases hu : u = root
      · subst u
        exact huv.ne (hroot.symm.trans huv')
      · exact heN ⟨u,hu,by rw [huv']⟩
    have hvp : p v ≠ u := by
      intro hvu
      by_cases hv : v = root
      · subst v
        exact huv.symm.ne (hroot.symm.trans hvu)
      · exact heN ⟨v,hv,by rw [hvu]; exact Sym2.eq_swap⟩
    obtain ⟨q,hcy,_,hlen,hpar⟩ := exists_short_parent_cycle G root p hp huv hup hvp
    let r := Walk.cons huv q
    refine ⟨u,r,hcy,hlen,?_⟩
    intro j hj
    suffices h : j = s(u,v) ∨ j ∉ q.edges by
      by_cases hje : j = s(u,v)
      · subst j
        simp [r, Walk.edges_cons]
      simp [r, Walk.edges_cons, hje,h.resolve_left hje]
    right
    intro hjq
    have hN := (mem_filter.mp hj).2
    induction j using Sym2.ind with
    | _ a b =>
      rcases hpar a b hjq with ⟨ha,hab⟩ | ⟨hb,hba⟩
      · exact hN ⟨a,ha,by rw [hab]⟩
      · exact hN ⟨b,hb,by rw [hba]; exact Sym2.eq_swap⟩

/-- The binary fundamental cycle has support on at most five host edges. -/
theorem nonParent_cycle_vector {V : Type*} [Fintype V] {G : SimpleGraph V}
    (root : V) (p : V → V) (hroot : p root = root)
    (hp : ∀ w ≠ root, G.Adj w (p w) ∧ p (p w) = root)
    (e : Sym2 V) (he : e ∈ nonParentEdges G root p) :
    ∃ z : Sym2 V → ZMod 2, parityIncidence z = 0 ∧
      (∀ j, z j ≠ 0 → j ∈ G.edgeSet) ∧
      (∀ j ∈ nonParentEdges G root p, z j = if j = e then 1 else 0) ∧
      (univ.filter fun j => z j ≠ 0).card ≤ 5 := by
  obtain ⟨a,r,hcy,hlen,hcoords⟩ := nonParent_cycle_walk root p hroot hp e he
  refine ⟨fun j => if j ∈ r.edges then 1 else 0, cycle_indicator_parity r hcy, ?_, ?_, ?_⟩
  · intro j hj
    have hm : j ∈ r.edges := by
      by_contra hn
      exact hj (ite_eq_right hn)
    induction j using Sym2.ind with
    | _ a b => exact r.adj_of_mem_edges hm
  · intro j hj
    change (if j ∈ r.edges then (1 : ZMod 2) else 0) =
      (if j = e then 1 else 0)
    simp only [hcoords j hj]
  · have hs : (univ.filter fun j : Sym2 V => (if j ∈ r.edges then (1 : ZMod 2) else 0) ≠ 0) =
        r.edges.toFinset := by
      ext j
      by_cases hj : j ∈ r.edges <;> simp [hj]
    rw [hs,List.toFinset_card_of_nodup hcy.isTrail.edges_nodup,Walk.length_edges]
    exact hlen

/-- The binary even-degree space of the host is generated by its fundamental
cycles, with at most five edges in each generator. -/
theorem host_parity_expansion {V : Type*} [Fintype V] {G : SimpleGraph V}
    (root : V) (p : V → V) (hroot : p root = root)
    (hp : ∀ w ≠ root, G.Adj w (p w) ∧ p (p w) = root)
    (f : Sym2 V → ZMod 2) (hf : parityIncidence f = 0)
    (hsupp : ∀ j, f j ≠ 0 → j ∈ G.edgeSet) :
    ∃ cycles : Sym2 V → Sym2 V → ZMod 2,
      (∀ e ∈ nonParentEdges G root p, parityIncidence (cycles e) = 0 ∧
        (∀ j, cycles e j ≠ 0 → j ∈ G.edgeSet) ∧
        (∀ j ∈ nonParentEdges G root p, cycles e j = if j = e then 1 else 0) ∧
        (univ.filter fun j => cycles e j ≠ 0).card ≤ 5) ∧
      f = ∑ e ∈ nonParentEdges G root p, f e • cycles e := by
  classical
  let N := nonParentEdges G root p
  let cycles (e : Sym2 V) := if he : e ∈ N then
    Classical.choose (nonParent_cycle_vector root p hroot hp e he) else 0
  have hc (e) (he : e ∈ N) : parityIncidence (cycles e) = 0 ∧
      (∀ j, cycles e j ≠ 0 → j ∈ G.edgeSet) ∧
      (∀ j ∈ N, cycles e j = if j = e then 1 else 0) ∧
      (univ.filter fun j => cycles e j ≠ 0).card ≤ 5 := by
    dsimp only [cycles]
    split
    · exact Classical.choose_spec (nonParent_cycle_vector root p hroot hp e he)
    · contradiction
  refine ⟨cycles, hc, ?_⟩
  · let g := ∑ e ∈ N, f e • cycles e
    have hg : parityIncidence g = 0 := by
      dsimp only [g]
      rw [map_sum]
      exact sum_eq_zero (fun e he => by
        rw [map_smul, (hc e he).1, smul_zero])
    have hcoord (j) (hj : j ∈ N) : g j = f j := by
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc
        _ = ∑ e ∈ N, if e = j then f e else 0 := by
          apply sum_congr rfl
          intro e he
          rw [(hc e he).2.2.1 j hj]
          by_cases h : e = j
          · subst e
            simp
          · simp [h, Ne.symm h]
        _ = f j := by simp [hj]
    have hzero (j) (hj : j ∉ G.edgeSet) : g j = 0 := by
      simp only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply sum_eq_zero
      intro e he
      have hz : cycles e j = 0 := by
        by_contra hz
        exact hj ((hc e he).2.1 j hz)
      rw [hz, mul_zero]
    apply sub_eq_zero.mp
    change f - g = 0
    apply parityIncidence_parent_kernel root p (fun w hw => (hp w hw).2)
    · rw [map_sub, hf, hg] <;> exact sub_self (0 : V → ZMod 2)
    · intro j hj
      change f j - g j ≠ 0 at hj
      have he : j ∈ G.edgeSet := by
        by_contra hn
        have hz : f j = 0 := by
          by_contra hz
          exact hn (hsupp j hz)
        exact hj (by simp [hz, hzero j hn])
      by_contra hn
      have hN : j ∈ N := mem_filter.mpr ⟨mem_edgeFinset.mpr he, hn⟩
      exact hj (by rw [hcoord j hN, sub_self])

/-- Reduction of an integer edge vector of even vertex degrees to the
fundamental cycle system of a dense skeleton. -/
theorem dense_host_integral_parity_expansion {V : Type*} [Fintype V]
    (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 0 < (1-4*d₁)*C.order) (root : V)
    (f : Sym2 V → ℤ) (hsupp : ∀ j, f j ≠ 0 → j ∈ C.graph.edgeSet)
    (heven : ∀ v : V, Even (∑ e : Sym2 V, if v ∈ e then f e else 0)) :
    ∃ p : V → V, ∃ cycles : Sym2 V → Sym2 V → ZMod 2,
      (∀ e ∈ nonParentEdges C.graph root p, parityIncidence (cycles e) = 0 ∧
        (∀ j, cycles e j ≠ 0 → j ∈ C.graph.edgeSet) ∧
        (∀ j ∈ nonParentEdges C.graph root p, cycles e j = if j = e then 1 else 0) ∧
        (univ.filter fun j => cycles e j ≠ 0).card ≤ 5) ∧
      (fun j => (f j : ZMod 2)) =
        ∑ e ∈ nonParentEdges C.graph root p, (f e : ZMod 2) • cycles e := by
  obtain ⟨p,hroot,hp⟩ := depth_two_parent_map C hdegree hspace root
  refine ⟨p,host_parity_expansion root p hroot hp (fun j => (f j : ZMod 2)) ?_ ?_⟩
  · ext v
    change (∑ e : Sym2 V, if v ∈ e then (f e : ZMod 2) else 0) = 0
    obtain ⟨k,hk⟩ := heven v
    have hcast : (∑ e : Sym2 V, if v ∈ e then (f e : ZMod 2) else 0) =
        ((∑ e : Sym2 V, if v ∈ e then f e else 0 : ℤ) : ZMod 2) := by
      rw [Int.cast_sum]
      exact sum_congr rfl (fun e _ => by split <;> simp_all)
    rw [hcast,hk,Int.cast_add,← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro j hj
    apply hsupp
    intro h
    exact hj (by simp [h])

end DLP.Round15

#print axioms DLP.Round15.cycle_indicator_parity
#print axioms DLP.Round15.nonParent_cycle_walk
#print axioms DLP.Round15.nonParent_cycle_vector
#print axioms DLP.Round15.host_parity_expansion
#print axioms DLP.Round15.dense_host_integral_parity_expansion
