module

public import DLP.Trades
public import R14HostSlices
public import R15AlgebraCandidate

@[expose] public section

namespace DLP.Round15

open Finset Classical

variable {V : Type*} [Fintype V]

private theorem edgeVector_swap (r s : V) : Trades.edgeVector r s = Trades.edgeVector s r := by
  simp only [Trades.edgeVector, Sym2.eq_swap]

/-- The first generator step of R15 §2. Cancelling the common triangle in
the two K4 relations gives a signed list of six ordinary triangles. -/
theorem incident_edge_certificate (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1 - d₁) * C.order ≤ C.degree u) (S : Finset V)
    (hspace : (S.card : ℝ) < (1 - 4 * d₁) * C.order) {u v w : V}
    (huv : C.graph.Adj u v) (huw : C.graph.Adj u w) :
    ∃ pos neg : List (Finset V),
      pos.length + neg.length ≤ 6 ∧
      (∀ T ∈ pos, C.graph.IsNClique 3 T) ∧ (∀ T ∈ neg, C.graph.IsNClique 3 T) ∧
      (pos.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum -
        (neg.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum =
        (2 : ℤ) • (Trades.edgeVector u v - Trades.edgeVector u w) := by
  obtain ⟨x, y, _, _, hxy, ⟨hux, hvx, hwx⟩, ⟨huy, hvy, hwy⟩⟩ :=
    Round14.incident_edge_placements C hdegree S hspace u v w
  refine ⟨[{u,v,x}, {u,v,y}, {w,x,y}], [{u,w,x}, {u,w,y}, {v,x,y}], by simp, ?_, ?_, ?_⟩
  · intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl
    · exact SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hux, hvx⟩
    · exact SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, huy, hvy⟩
    · exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hwx, hwy, hxy⟩
  · intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl
    · exact SimpleGraph.is3Clique_triple_iff.mpr ⟨huw, hux, hwx⟩
    · exact SimpleGraph.is3Clique_triple_iff.mpr ⟨huw, huy, hwy⟩
    · exact SimpleGraph.is3Clique_triple_iff.mpr ⟨hvx, hvy, hxy⟩
  · change Trades.triangleVector u v x + (Trades.triangleVector u v y +
        (Trades.triangleVector w x y + 0)) -
      (Trades.triangleVector u w x + (Trades.triangleVector u w y +
        (Trades.triangleVector v x y + 0))) = _
    rw [Trades.triangleVector_eq huv.ne hux.ne hvx.ne,
      Trades.triangleVector_eq huv.ne huy.ne hvy.ne,
      Trades.triangleVector_eq hwx.ne hwy.ne hxy.ne,
      Trades.triangleVector_eq huw.ne hux.ne hwx.ne,
      Trades.triangleVector_eq huw.ne huy.ne hwy.ne,
      Trades.triangleVector_eq hvx.ne hvy.ne hxy.ne]
    abel

/-- Joining one endpoint of each edge through a common neighbour realizes
the difference of doubled edge vectors by three incident-edge certificates. -/
theorem doubled_edge_certificate (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1 - d₁) * C.order ≤ C.degree u)
    (hspace : 0 < (1 - 4 * d₁) * C.order) {u v a b : V}
    (huv : C.graph.Adj u v) (hab : C.graph.Adj a b) :
    ∃ pos neg : List (Finset V),
      pos.length + neg.length ≤ 18 ∧
      (∀ T ∈ pos, C.graph.IsNClique 3 T) ∧ (∀ T ∈ neg, C.graph.IsNClique 3 T) ∧
      (pos.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum -
        (neg.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum =
        (2 : ℤ) • (Trades.edgeVector u v - Trades.edgeVector a b) := by
  have hS : ((∅ : Finset V).card : ℝ) < (1 - 4 * d₁) * C.order := by simpa using hspace
  obtain ⟨x, _, _, _, _, ⟨hux, hax, _⟩, _⟩ :=
    Round14.incident_edge_placements C hdegree ∅ hS u a a
  obtain ⟨p₁, n₁, h₁, hp₁, hn₁, e₁⟩ := incident_edge_certificate C hdegree ∅ hS huv hux
  obtain ⟨p₂, n₂, h₂, hp₂, hn₂, e₂⟩ :=
    incident_edge_certificate C hdegree ∅ hS hux.symm hax.symm
  obtain ⟨p₃, n₃, h₃, hp₃, hn₃, e₃⟩ := incident_edge_certificate C hdegree ∅ hS hax hab
  refine ⟨(p₁ ++ p₂) ++ p₃, (n₁ ++ n₂) ++ n₃, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro T hT
    simp only [List.mem_append] at hT
    rcases hT with (hT | hT) | hT
    · exact hp₁ T hT
    · exact hp₂ T hT
    · exact hp₃ T hT
  · intro T hT
    simp only [List.mem_append] at hT
    rcases hT with (hT | hT) | hT
    · exact hn₁ T hT
    · exact hn₂ T hT
    · exact hn₃ T hT
  · let A (ts : List (Finset V)) := (ts.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum
    change A ((p₁ ++ p₂) ++ p₃) - A ((n₁ ++ n₂) ++ n₃) = _
    change A p₁ - A n₁ = _ at e₁
    change A p₂ - A n₂ = _ at e₂
    change A p₃ - A n₃ = _ at e₃
    calc
      _ = (A p₁ - A n₁) + (A p₂ - A n₂) + (A p₃ - A n₃) := by
        simp only [A, List.map_append, List.sum_append]
        abel
      _ = _ := by
        rw [e₁, e₂, e₃, edgeVector_swap x u, edgeVector_swap x a]
        abel

/-- A triangle through the base edge, corrected by two incident-edge
certificates, realizes six copies of the base edge. -/
theorem base_edge_certificate (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1 - d₁) * C.order ≤ C.degree u)
    (hspace : 0 < (1 - 4 * d₁) * C.order) {u v : V} (huv : C.graph.Adj u v) :
    ∃ pos neg : List (Finset V),
      pos.length + neg.length ≤ 14 ∧
      (∀ T ∈ pos, C.graph.IsNClique 3 T) ∧ (∀ T ∈ neg, C.graph.IsNClique 3 T) ∧
      (pos.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum -
        (neg.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum =
        (6 : ℤ) • Trades.edgeVector u v := by
  have hS : ((∅ : Finset V).card : ℝ) < (1 - 4 * d₁) * C.order := by simpa using hspace
  obtain ⟨x, _, _, _, _, ⟨hux, hvx, _⟩, _⟩ :=
    Round14.incident_edge_placements C hdegree ∅ hS u v v
  let T : Finset V := {u, v, x}
  have hT : C.graph.IsNClique 3 T := SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hux, hvx⟩
  obtain ⟨p₁, n₁, h₁, hp₁, hn₁, e₁⟩ := incident_edge_certificate C hdegree ∅ hS hux huv
  obtain ⟨p₂, n₂, h₂, hp₂, hn₂, e₂⟩ :=
    incident_edge_certificate C hdegree ∅ hS hvx huv.symm
  refine ⟨([T, T] ++ n₁) ++ n₂, p₁ ++ p₂, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · intro Q hQ
    simp only [List.mem_append] at hQ
    rcases hQ with (hQ | hQ) | hQ
    · have he : Q = T := by simpa using hQ
      rw [he]
      exact hT
    · exact hn₁ Q hQ
    · exact hn₂ Q hQ
  · intro Q hQ
    exact (List.mem_append.mp hQ).elim (hp₁ Q) (hp₂ Q)
  · let A (ts : List (Finset V)) := (ts.map (fun Q => TypedTriangle.ind (TypedTriangle.triEdges Q))).sum
    change A (([T, T] ++ n₁) ++ n₂) - A (p₁ ++ p₂) = _
    change A p₁ - A n₁ = _ at e₁
    change A p₂ - A n₂ = _ at e₂
    have hsum (l m : List (Finset V)) : A (l ++ m) = A l + A m := by
      simp only [A, List.map_append, List.sum_append]
    have hTsum : A [T, T] = Trades.triangleVector u v x + Trades.triangleVector u v x := by
      simp [A, T, Trades.triangleVector]
    calc
      _ = Trades.triangleVector u v x + Trades.triangleVector u v x -
          (A p₁ - A n₁) - (A p₂ - A n₂) := by
        rw [hsum, hsum, hsum, hTsum]
        abel
      _ = _ := by
        rw [e₁, e₂, edgeVector_swap v u, Trades.triangleVector_eq huv.ne hux.ne hvx.ne]
        abel

/-- The even part of the ordinary incidence lattice lies in the triangle
span. The index type can be the unordered edges with chosen endpoints. -/
theorem even_lattice_mem (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1 - d₁) * C.order ≤ C.degree u)
    (hspace : 0 < (1 - 4 * d₁) * C.order) {E : Type*} [Fintype E]
    (ends : E → V × V) (hends : ∀ e, C.graph.Adj (ends e).1 (ends e).2)
    (e₀ : E) (z : E → ℤ) (hmass : 3 ∣ ∑ e, z e) :
    (2 : ℤ) • (∑ e, z e • Trades.edgeVector (ends e).1 (ends e).2) ∈
      Trades.faceLattice (C.graph.cliqueFinset 3) := by
  let L := Trades.faceLattice (C.graph.cliqueFinset 3)
  let unit (e : E) := Trades.edgeVector (ends e).1 (ends e).2
  let A (ts : List (Finset V)) := (ts.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T))).sum
  have hmem (ts : List (Finset V)) (h : ∀ T ∈ ts, C.graph.IsNClique 3 T) : A ts ∈ L := by
    induction ts with
    | nil => exact L.zero_mem
    | cons T ts ih =>
      have hT : TypedTriangle.ind (TypedTriangle.triEdges T) ∈ L := by
        apply Submodule.subset_span
        exact ⟨T, SimpleGraph.mem_cliqueFinset_iff.mpr (h T (List.mem_cons_self ..)), rfl⟩
      exact L.add_mem hT (ih (fun U hU => h U (List.mem_cons_of_mem T hU)))
  have hdiff (e : E) : (2 : ℤ) • (unit e - unit e₀) ∈ L := by
    obtain ⟨p, n, _, hp, hn, he⟩ :=
      doubled_edge_certificate C hdegree hspace (hends e) (hends e₀)
    exact he ▸ L.sub_mem (hmem p hp) (hmem n hn)
  have hbase : (6 : ℤ) • unit e₀ ∈ L := by
    obtain ⟨p, n, _, hp, hn, he⟩ := base_edge_certificate C hdegree hspace (hends e₀)
    exact he ▸ L.sub_mem (hmem p hp) (hmem n hn)
  obtain ⟨q, hq⟩ := hmass
  change (2 : ℤ) • (∑ e, z e • unit e) ∈ L
  rw [← even_lattice_expansion unit e₀ z q hq]
  exact L.add_mem (L.sum_mem (fun e _ => L.smul_mem (z e) (hdiff e))) (L.smul_mem q hbase)

/-- A parent map for the depth-two tree in R15 §3. Each non-root vertex
uses a graph edge to its parent and reaches the root after two steps. -/
theorem depth_two_parent_map (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1 - d₁) * C.order ≤ C.degree u)
    (hspace : 0 < (1 - 4 * d₁) * C.order) (root : V) :
    ∃ p : V → V, p root = root ∧
      ∀ v ≠ root, C.graph.Adj v (p v) ∧ p (p v) = root := by
  have hS : ((∅ : Finset V).card : ℝ) < (1 - 4 * d₁) * C.order := by simpa using hspace
  have hcommon (v : V) : ∃ x, C.graph.Adj v x ∧ C.graph.Adj x root := by
    obtain ⟨x, _, _, _, _, ⟨hvx, hrx, _⟩, _⟩ :=
      Round14.incident_edge_placements C hdegree ∅ hS v root root
    exact ⟨x, hvx, hrx.symm⟩
  let p (v : V) := if v = root ∨ C.graph.Adj v root then root else Classical.choose (hcommon v)
  have hroot : p root = root := by simp [p]
  refine ⟨p, hroot, ?_⟩
  intro v hv
  by_cases hadj : C.graph.Adj v root
  · have hp : p v = root := by simp [p, hadj]
    exact ⟨by simpa only [hp] using hadj, by simpa only [hp] using hroot⟩
  · have hp : p v = Classical.choose (hcommon v) := by simp [p, hv, hadj]
    have hx := Classical.choose_spec (hcommon v)
    refine ⟨by simpa only [hp] using hx.1, ?_⟩
    rw [hp]
    simp [p, hx.2]

end DLP.Round15

#print axioms DLP.Round15.incident_edge_certificate
#print axioms DLP.Round15.doubled_edge_certificate
#print axioms DLP.Round15.base_edge_certificate
#print axioms DLP.Round15.even_lattice_mem
#print axioms DLP.Round15.depth_two_parent_map
