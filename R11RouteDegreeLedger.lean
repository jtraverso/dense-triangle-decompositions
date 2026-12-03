module

public import R11OrdinaryRouting
public import R14ProtectedGraph

@[expose] public section

namespace DLP.Round11
open Finset SimpleGraph

noncomputable section
open Classical

variable {V I : Type*} [Fintype V]

/-- The original edge has endpoints `u,v`, and its route is `u,x,y,z,v`. -/
structure FourEdgeRoute (V : Type*) where
  u : V
  x : V
  y : V
  z : V
  v : V

def FourEdgeRoute.edges (p : FourEdgeRoute V) : Finset (Sym2 V) :=
  {s(p.u,p.x),s(p.x,p.y),s(p.y,p.z),s(p.z,p.v)}

def FourEdgeRoute.rootUses (p : FourEdgeRoute V) (w : V) : ℕ :=
  (if w = p.u then 1 else 0) + (if w = p.v then 1 else 0)

def FourEdgeRoute.auxUses (p : FourEdgeRoute V) (w : V) : ℕ :=
  (if w = p.x then 1 else 0) + (if w = p.y then 1 else 0) + (if w = p.z then 1 else 0)

private def FourEdgeRoute.neighbors (p : FourEdgeRoute V) (w : V) : Finset V :=
  (if w = p.u then {p.x} else ∅) ∪ (if w = p.v then {p.z} else ∅) ∪
    (if w = p.x then {p.u,p.y} else ∅) ∪ (if w = p.y then {p.x,p.z} else ∅) ∪
    (if w = p.z then {p.y,p.v} else ∅)

private theorem FourEdgeRoute.mem_neighbors (p : FourEdgeRoute V) {w z : V} (h : s(w,z) ∈ p.edges) :
    z ∈ p.neighbors w := by
  simp only [FourEdgeRoute.edges,mem_insert,mem_singleton,Sym2.eq_iff] at h
  rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) |
    (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;>
    simp [FourEdgeRoute.neighbors]

private theorem FourEdgeRoute.neighbors_card (p : FourEdgeRoute V) (w : V) :
    (p.neighbors w).card ≤ p.rootUses w + 2*p.auxUses w := by
  have hsingle (u z : V) : (if w = u then ({z} : Finset V) else ∅).card ≤ if w = u then 1 else 0 := by
    split_ifs <;> simp
  have hpair (u x y : V) : (if w = u then ({x,y} : Finset V) else ∅).card ≤ 2*(if w = u then 1 else 0) := by
    split_ifs
    · simp only [mul_one]
      exact (card_insert_le _ _).trans (by simp)
    · simp
  dsimp only [FourEdgeRoute.neighbors,FourEdgeRoute.rootUses,FourEdgeRoute.auxUses]
  refine (card_union_le _ _).trans ?_
  linarith [card_union_le ((if w = p.u then ({p.x} : Finset V) else ∅) ∪
      (if w = p.v then {p.z} else ∅) ∪ (if w = p.x then {p.u,p.y} else ∅))
      (if w = p.y then {p.x,p.z} else ∅),
    card_union_le ((if w = p.u then ({p.x} : Finset V) else ∅) ∪
      (if w = p.v then {p.z} else ∅)) (if w = p.x then {p.u,p.y} else ∅),
    card_union_le (if w = p.u then ({p.x} : Finset V) else ∅) (if w = p.v then {p.z} else ∅),
    hsingle p.u p.x,hsingle p.v p.z,hpair p.x p.u p.y,hpair p.y p.x p.z,hpair p.z p.y p.v]

set_option maxHeartbeats 1300000 in
/-- Protecting all routed edges adds at most one neighbor per root
role and two per auxiliary role, even when different routes reuse vertices. -/
theorem protected_routes_degree (D : SimpleGraph V) [DecidableRel D.Adj]
    (s : Finset I) (p : I → FourEdgeRoute V) (w : V) :
    ((Round14.protectEdges D (s.biUnion (fun i => (p i).edges))).neighborFinset w).card ≤
      (D.neighborFinset w).card + (∑ i ∈ s, (p i).rootUses w) + 2*(∑ i ∈ s, (p i).auxUses w) := by
  let N := s.biUnion (fun i => (p i).neighbors w)
  have hsub : (Round14.protectEdges D (s.biUnion (fun i => (p i).edges))).neighborFinset w ⊆
      D.neighborFinset w ∪ N := by
    intro z hz
    simp only [mem_neighborFinset] at hz
    change D.Adj w z ∨ _ at hz
    rcases hz with hD | hr
    · exact mem_union_left _ (by simpa only [mem_neighborFinset] using hD)
    · have he : s(w,z) ∈ s.biUnion (fun i => (p i).edges) := hr.1
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,(p i).mem_neighbors he⟩)
  calc
    _ ≤ (D.neighborFinset w ∪ N).card := card_le_card hsub
    _ ≤ (D.neighborFinset w).card + N.card := card_union_le _ _
    _ ≤ (D.neighborFinset w).card + ∑ i ∈ s, ((p i).neighbors w).card :=
      Nat.add_le_add_left card_biUnion_le _
    _ ≤ (D.neighborFinset w).card + ∑ i ∈ s, ((p i).rootUses w + 2*(p i).auxUses w) :=
      Nat.add_le_add_left (sum_le_sum fun i _ => (p i).neighbors_card w) _
    _ = _ := by rw [sum_add_distrib,← mul_sum,add_assoc]

/-- Three auxiliary roles per route bound the number of vertices at the cap. -/
theorem route_auxiliary_cap (s : Finset I) (p : I → FourEdgeRoute V) (K : ℕ) :
    K*((univ : Finset V).filter (fun w => K ≤ ∑ i ∈ s, (p i).auxUses w)).card ≤ 3*s.card := by
  let A := (univ : Finset V).filter (fun w => K ≤ ∑ i ∈ s, (p i).auxUses w)
  calc
    _ = ∑ _ ∈ A, K := by simp [A,mul_comm]
    _ ≤ ∑ w ∈ A, ∑ i ∈ s, (p i).auxUses w := sum_le_sum (fun w hw => (mem_filter.mp hw).2)
    _ ≤ ∑ w : V, ∑ i ∈ s, (p i).auxUses w :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ i ∈ s, ∑ w : V, (p i).auxUses w := sum_comm
    _ = _ := by
      simp [FourEdgeRoute.auxUses,sum_add_distrib,mul_comm]

end
end DLP.Round11

#print axioms DLP.Round11.protected_routes_degree
#print axioms DLP.Round11.route_auxiliary_cap
