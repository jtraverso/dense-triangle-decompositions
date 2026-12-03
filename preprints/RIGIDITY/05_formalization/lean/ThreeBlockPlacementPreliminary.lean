import ThreeBlockPlacementScaleBudget

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

/-- The preliminary types have bounded degree even when the number of
earlier vertices grows. The lower count threshold only depends on the
width, the number of types, and the loss from the frozen diagram. -/
theorem placement_pack_preliminary {V C I : Type*} [Fintype V] {cell : V → C}
    (G : Host V I) (F : Set (Multiset I)) (size : C → ℝ)
    (earlier : PlacementDemand cell → ℕ) (types : List (PlacementDemand cell))
    (used : Finset (Sym2 V)) (H q A W : ℕ)
    (hUsed : ∀ u v, placementDirectedDegree cell used u v ≤ H)
    (hOrder : types.Pairwise (fun P T => P.count ≤ T.count)) (hLen : types.length ≤ q)
    (hAllowed : ∀ P ∈ types, P.Allows G F)
    (hWindow : ∀ P ∈ types, let D := A+W
      D+4*D*(H+2*q*D+D) < P.count ∧ P.count ≤ A*(earlier P+1))
    (hSize : ∀ P ∈ types, ∀ x, P.Contains x → (earlier P : ℝ)+1 ≤ size x)
    (hWidth : ∀ P ∈ types, ∀ u, P.Contains (cell u) →
      (P.degree u : ℝ) ≤ (P.count : ℝ)/size (cell u)+W) :
    ∃ pieces : List (Finset (Finset V)),
      List.Forall₂ (fun P D => P.Realizes G F D) types pieces ∧
      pieces.Pairwise (fun D E => Disjoint (D.biUnion triEdges) (E.biUnion triEdges)) ∧
      (∀ D ∈ pieces, Disjoint (D.biUnion triEdges) used) ∧
      ∀ u v, placementDirectedDegree cell (used ∪ placementEdgeUnion pieces) u v ≤ H+q*(A+W) := by
  let D := A+W
  have hCap (P : PlacementDemand cell) (hp : P ∈ types) (u : V) : P.degree u ≤ D := by
    by_cases hP : P.Contains (cell u)
    · have hs := hSize P hp (cell u) hP
      have hPositive : 0 < size (cell u) := (by positivity : 0 < (earlier P : ℝ)+1).trans_le hs
      have hn : (P.count : ℝ) ≤ (A : ℝ)*((earlier P : ℝ)+1) := by
        exact_mod_cast (hWindow P hp).2
      have hRatio : (P.count : ℝ)/size (cell u) ≤ A :=
        (div_le_iff₀ hPositive).2 (hn.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg A)))
      exact_mod_cast ((hWidth P hp u hP).trans (add_le_add hRatio le_rfl))
    · have hx : P.first u = 0 := Nat.eq_zero_of_not_pos
        (fun h => hP (Or.inl (P.firstSupport u h).symm))
      have hy : P.second u = 0 := Nat.eq_zero_of_not_pos
        (fun h => hP (Or.inr (Or.inl (P.secondSupport u h).symm)))
      have hz : P.third u = 0 := Nat.eq_zero_of_not_pos
        (fun h => hP (Or.inr (Or.inr (P.thirdSupport u h).symm)))
      simp [PlacementDemand.degree,hx,hy,hz]
  have hCost (a b c : C) : placementCountCost (fun _ => D) H q a b c = D+4*D*(H+2*q*D+D) := by
    unfold placementCountCost
    ring
  obtain ⟨pieces,hReal,hSep,hFree,hBudget⟩ :=
    placement_pack_by_count G F (fun _ _ => D) H q types used hUsed hOrder hLen
      (fun _ _ _ _ => le_rfl) hAllowed hCap (fun P hp => by
        simp only [hCost]
        exact ⟨(hWindow P hp).1,(hWindow P hp).1⟩)
  refine ⟨pieces,hReal,hSep,hFree,fun u v => (hBudget u v).trans ?_⟩
  have hs : placementLoadSum types u v ≤ types.length*D := by
    unfold placementLoadSum
    have h := List.sum_le_length_nsmul (l := types.map (fun P => P.directedLoad u v)) D
      (fun n hn => by
        obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hn
        exact (P.directedLoad_le_degree u v).trans (hCap P hp u))
    simpa only [List.length_map,nsmul_eq_mul,Nat.cast_id] using h
  exact Nat.add_le_add_left (hs.trans (Nat.mul_le_mul_right _ hLen)) _

#print axioms placement_pack_preliminary

end

end DLP.PaperC
