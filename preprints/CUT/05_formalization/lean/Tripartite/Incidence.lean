module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators

namespace FractionalTripartite

/-- A finite family of directed triangles. The incidence descriptions include
exact conservation at each vertex and index uniqueness for a completing vertex. -/
public structure DirectedTriangles (V E T : Type*) [Fintype V] [Fintype E] [Fintype T] where
  tail : E → V
  head : E → V
  vertex : T → Fin 3 → V
  vertex_injective : ∀ t, Function.Injective (vertex t)
  edge : T → Fin 3 → E
  edge_injective : ∀ t, Function.Injective (edge t)
  tail_edge : ∀ t i, tail (edge t i) = vertex t i
  head_edge : ∀ t i, head (edge t i) = vertex t (i+1)
  completionUnique : ∀ e, Set.InjOn (fun p : T × Fin 3 => vertex p.1 (p.2+2))
    {p | edge p.1 p.2 = e}

namespace DirectedTriangles

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
variable (G : DirectedTriangles V E T)

noncomputable section
open Classical

@[expose] public def tailSum (x : E → ℝ) (v : V) : ℝ :=
  ∑ e : E, if G.tail e = v then x e else 0

@[expose] public def headSum (x : E → ℝ) (v : V) : ℝ :=
  ∑ e : E, if G.head e = v then x e else 0

@[expose] public def Circulation (x : E → ℝ) : Prop :=
  ∀ v, G.tailSum x v = G.headSum x v

/-- The total weight of triangles covering an edge. -/
@[expose] public def edgeLoad (w : T → ℝ) (e : E) : ℝ :=
  ∑ t : T, ∑ i : Fin 3, if G.edge t i = e then w t else 0

@[expose] public def vertexLoad (w : T → ℝ) (v : V) : ℝ :=
  ∑ t : T, ∑ i : Fin 3, if G.vertex t i = v then w t else 0

public theorem finish_edgeLoad (w : T → ℝ) (c : E → ℝ) :
    (∑ e, c e * G.edgeLoad w e) = ∑ t, w t * ∑ i, c (G.edge t i) := by
  simp only [edgeLoad, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite, mul_zero]
  simp [eq_comm, mul_comm]

public theorem finish_vertexLoad (w : T → ℝ) (d : V → ℝ) :
    (∑ v, d v * G.vertexLoad w v) = ∑ t, w t * ∑ i, d (G.vertex t i) := by
  simp only [vertexLoad, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite, mul_zero]
  simp [eq_comm, mul_comm]

public theorem tailSum_nonneg {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (v : V) :
    0 ≤ G.tailSum x v :=
  Finset.sum_nonneg fun e _ => by split <;> simp_all

public theorem tailSum_ge {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (e : E) :
    x e ≤ G.tailSum x (G.tail e) := by
  simpa [tailSum] using
    (Finset.single_le_sum (f := fun f : E => if G.tail f = G.tail e then x f else 0)
      (fun f _ => by split <;> simp_all) (Finset.mem_univ e))

public theorem headSum_ge {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) (e : E) :
    x e ≤ G.headSum x (G.head e) := by
  simpa [headSum] using
    (Finset.single_le_sum (f := fun f : E => if G.head f = G.head e then x f else 0)
      (fun f _ => by split <;> simp_all) (Finset.mem_univ e))

public theorem sum_tail (x : E → ℝ) (g : V → ℝ) :
    (∑ v, G.tailSum x v * g v) = ∑ e, x e * g (G.tail e) := by
  simp only [tailSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [ite_mul, zero_mul]
  simp [eq_comm]

public theorem sum_head (x : E → ℝ) (g : V → ℝ) :
    (∑ v, G.headSum x v * g v) = ∑ e, x e * g (G.head e) := by
  simp only [headSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [ite_mul, zero_mul]
  simp [eq_comm]

public theorem tail_add_smul (x y : E → ℝ) (s : ℝ) (v : V) :
    G.tailSum (fun e => x e + s*y e) v = G.tailSum x v + s*G.tailSum y v := by
  unfold tailSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp_all

public theorem head_add_smul (x y : E → ℝ) (s : ℝ) (v : V) :
    G.headSum (fun e => x e + s*y e) v = G.headSum x v + s*G.headSum y v := by
  unfold headSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split <;> simp_all

public theorem tail_sub (x y : E → ℝ) (v : V) :
    G.tailSum (fun e => x e - y e) v = G.tailSum x v - G.tailSum y v := by
  simpa [sub_eq_add_neg] using G.tail_add_smul x y (-1) v

public theorem head_sub (x y : E → ℝ) (v : V) :
    G.headSum (fun e => x e - y e) v = G.headSum x v - G.headSum y v := by
  simpa [sub_eq_add_neg] using G.head_add_smul x y (-1) v

end

end DirectedTriangles

end FractionalTripartite
