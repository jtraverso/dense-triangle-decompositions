module

public import R15CycleIncidence
public import R15CycleFill
public import R15DenseFill
public import RequestProject.TypedTriangle.Packing

@[expose] public section

namespace DLP.Round15
open Finset Classical SimpleGraph

noncomputable section
variable {V : Type*}

private def edgeBit (j : Sym2 V) (a b : V) : ZMod 2 :=
  if j = s(a,b) then 1 else 0

private theorem edgeBit_symm (j : Sym2 V) (a b : V) :
    edgeBit j a b = edgeBit j b a := by
  unfold edgeBit
  rw [Sym2.eq_swap (a := a) (b := b)]

private def faceBit (j : Sym2 V) (T : Finset V) : ZMod 2 :=
  (TypedTriangle.ind (TypedTriangle.triEdges T) j : ℤ)

private theorem faceBit_eq {G : SimpleGraph V} {a b c : V}
    (h : G.IsNClique 3 {a,b,c}) (j : Sym2 V) :
    faceBit j {a,b,c} = triangleBoundary (edgeBit j) a b c := by
  obtain ⟨hab,hac,hbc⟩ := is3Clique_triple_iff.mp h
  have hvec := congrFun (Trades.triangleVector_eq hab.ne hac.ne hbc.ne) j
  change TypedTriangle.ind (TypedTriangle.triEdges {a,b,c}) j =
    Trades.edgeVector a b j+Trades.edgeVector a c j+Trades.edgeVector b c j at hvec
  unfold faceBit triangleBoundary
  rw [hvec,Int.cast_add,Int.cast_add,edgeBit_symm j c a]
  have hEdge (a b : V) : ((Trades.edgeVector a b j : ℤ) : ZMod 2) = edgeBit j a b := by
    by_cases hj : j = s(a,b) <;> simp [Trades.edgeVector,TypedTriangle.ind,edgeBit,hj]
  rw [hEdge,hEdge,hEdge]
  ac_rfl

private theorem trail_edge_bits {E : Type*} [DecidableEq E] (l : List E) (hl : l.Nodup) (j : E) :
    (l.map (fun e => if j = e then (1 : ZMod 2) else 0)).sum =
      if j ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons,List.sum_cons,ih ht]
    by_cases hja : j = a
    · subst j
      simp [ha]
    · simp [hja]

variable [Fintype V]

/-- The modulo-two boundary of a short simple cycle is the sum of at most
seven ordinary host triangles. The unsigned list supplies an integer lift. -/
theorem short_cycle_ordinary_fill (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order)
    {a : V} (q : C.graph.Walk a a) (hq : q.IsCycle) (hmax : q.length ≤ 5) :
    ∃ ts : List (Finset V), ts.length ≤ 7 ∧
      (∀ T ∈ ts, C.graph.IsNClique 3 T) ∧
      ∀ j, (((ts.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T) j)).sum : ℤ) : ZMod 2)
        = (if j ∈ q.edges then 1 else 0 : ZMod 2) := by
  have hlo := hq.three_le_length
  have heq (ts : List (Finset V)) (j : Sym2 V) :
      (((ts.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T) j)).sum : ℤ) : ZMod 2) =
        (ts.map (faceBit j)).sum := by
    induction ts with
    | nil => simp
    | cons T ts ih => simp only [List.map_cons,List.sum_cons,Int.cast_add,ih,faceBit]
  have htrail := hq.isTrail.edges_nodup
  generalize hr : q.edges = l at htrail ⊢
  have hbits := trail_edge_bits l htrail
  have hseq : ∃ ts : List (Finset V), ts.length ≤ 7 ∧
      (∀ T ∈ ts, C.graph.IsNClique 3 T) ∧
      ∀ j, (ts.map (faceBit j)).sum =
        (l.map (fun e => if j = e then (1 : ZMod 2) else 0)).sum := by
    cases q with
    | nil => simp at hlo
    | @cons _ b _ hab q =>
      cases q with
      | nil => simp at hlo
      | @cons _ c _ hbc q =>
        cases q with
        | nil => simp at hlo
        | @cons _ d _ hcd q =>
          cases q with
          | nil =>
            subst l
            have ht := is3Clique_triple_iff.mpr ⟨hab,hcd.symm,hbc⟩
            refine ⟨[{a,b,c}], by simp, ?_, fun j => ?_⟩
            · intro T hT
              obtain rfl := List.mem_singleton.mp hT
              exact ht
            simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, faceBit_eq ht, triangleBoundary, edgeBit]
            ac_rfl
          | @cons _ e _ hde q =>
            cases q with
            | nil =>
              subst l
              obtain ⟨x,_,h₁,h₂,h₃,h₄⟩ := four_cycle_ordinary_fill C hdegree ∅
                (by simp; linarith) a b c d hab hbc hcd hde
              refine ⟨[{x,a,b},{x,b,c},{x,c,d},{x,d,a}],by simp,?_,fun j => ?_⟩
              · intro T hT
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hT
                rcases hT with rfl | rfl | rfl | rfl <;> assumption
              have h := four_cycle_cone (edgeBit j) (edgeBit_symm j) x a b c d
              simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero, faceBit_eq h₁, faceBit_eq h₂,
                faceBit_eq h₃, faceBit_eq h₄]
              simpa only [add_assoc,edgeBit] using h
            | @cons _ f _ hef q =>
              cases q with
              | nil =>
                subst l
                obtain ⟨x,y,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
                  five_cycle_ordinary_fill C hdegree ∅ (by simpa using hspace)
                    a b c d e hab hbc hcd hde hef
                refine ⟨[{x,a,b},{x,b,c},{x,c,d},{y,a,x},{y,x,d},{y,d,e},{y,e,a}],
                  by simp,?_,fun j => ?_⟩
                · intro T hT
                  simp only [List.mem_cons,List.not_mem_nil,or_false] at hT
                  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
                have h := five_cycle_fill (edgeBit j) (edgeBit_symm j) x y a b c d e
                simp only [Walk.edges_cons, Walk.edges_nil, List.map_cons, List.map_nil,
                  List.sum_cons, List.sum_nil, add_zero, faceBit_eq h₁, faceBit_eq h₂,
                  faceBit_eq h₃, faceBit_eq h₄, faceBit_eq h₅, faceBit_eq h₆,
                  faceBit_eq h₇]
                simpa only [add_assoc,edgeBit] using h
              | cons h q =>
                simp only [Walk.length_cons] at hmax
                omega
  obtain ⟨ts,hsize,hts,hinc⟩ := hseq
  exact ⟨ts,hsize,hts,fun j => (heq ts j).trans ((hinc j).trans (hbits j))⟩

private theorem indicator_mass (S : Finset (Sym2 V)) :
    (∑ j, TypedTriangle.ind S j) = (S.card : ℤ) := by
  have h : (univ : Finset (Sym2 V)).filter (· ∈ S) = S := by ext j; simp
  calc
    _ = ∑ _j ∈ (univ : Finset (Sym2 V)).filter (· ∈ S), (1 : ℤ) := by
      simp only [sum_filter,TypedTriangle.ind]
    _ = _ := by simp [h]

/-- Correcting the mass of the cycle by twice its length modulo three gives
an even residual of mass divisible by three and absolute mass at most 30. -/
theorem short_cycle_even_residual (C : Complex V) {d₁ : ℝ}
    (hdegree : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (hspace : 1 < (1-4*d₁)*C.order)
    {a : V} (q : C.graph.Walk a a) (hq : q.IsCycle) (hmax : q.length ≤ 5)
    (e₀ : Sym2 V) :
    ∃ ts : List (Finset V), ts.length ≤ 7 ∧
      (∀ T ∈ ts, C.graph.IsNClique 3 T) ∧
      let H := fun j => TypedTriangle.ind q.edges.toFinset j +
        2*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀} j
      let P := fun j => (ts.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T) j)).sum
      (∀ j, (2 : ℤ) ∣ H j-P j) ∧ (3 : ℤ) ∣ (∑ j, (H j-P j)) ∧
        (∑ j, |H j-P j|) ≤ 30 := by
  obtain ⟨ts,hsize,hts,hpar⟩ := short_cycle_ordinary_fill C hdegree hspace q hq hmax
  let H := fun j => TypedTriangle.ind q.edges.toFinset j +
    (2 : ℤ)*(q.length % 3 : ℕ)*TypedTriangle.ind {e₀} j
  let P := fun j => (ts.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T) j)).sum
  have hmassH : (∑ j, H j) = q.length + 2*(q.length % 3 : ℕ) := by
    dsimp only [H]
    rw [sum_add_distrib, ← mul_sum, indicator_mass, indicator_mass, card_singleton,
      Nat.cast_one, mul_one, List.toFinset_card_of_nodup hq.isTrail.edges_nodup,
      Walk.length_edges]
  have massList (xs : List (Finset V)) (hxs : ∀ T ∈ xs, C.graph.IsNClique 3 T) :
      (∑ j, (xs.map (fun T => TypedTriangle.ind (TypedTriangle.triEdges T) j)).sum) =
        (3 : ℤ)*xs.length := by
    induction xs with
    | nil => simp
    | cons T ts ih =>
      simp only [List.map_cons,List.sum_cons,sum_add_distrib,List.length_cons,Nat.cast_add,
        Nat.cast_one,indicator_mass]
      have hcard := TypedTriangle.card_triEdges_three (hxs T (List.mem_cons_self ..)).card_eq
      rw [hcard,ih (fun U hU => hxs U (List.mem_cons_of_mem T hU))]
      ring
  have hmassP : (∑ j, P j) = 3*ts.length := massList ts hts
  refine ⟨ts,hsize,hts,?_⟩
  change (∀ j, (2 : ℤ) ∣ H j-P j) ∧ (3 : ℤ) ∣ (∑ j, (H j-P j)) ∧
    (∑ j, |H j-P j|) ≤ 30
  refine ⟨fun j => ?_, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (H j-P j) 2).mp
    have hp : (P j : ZMod 2) = if j ∈ q.edges then 1 else 0 := hpar j
    rw [Int.cast_sub,hp]
    simp only [H,Int.cast_add,Int.cast_mul,Int.cast_ofNat,show (2 : ZMod 2) = 0 by decide,
      zero_mul,add_zero,TypedTriangle.ind,List.mem_toFinset]
    split <;> simp
  · have hmass : (∑ j, (H j-P j)) = q.length + 2*(q.length % 3 : ℕ) - 3*ts.length := by
      calc
        _ = (∑ j, H j) - (∑ j, P j) := sum_sub_distrib H P
        _ = _ := by rw [hmassH,hmassP]
    rw [hmass]
    omega
  · have hbound (j) : |H j-P j| ≤ H j+P j := by
      have hl (S : Finset (Sym2 V)) : 0 ≤ TypedTriangle.ind S j := by
        simp only [TypedTriangle.ind]
        split <;> norm_num
      have hH : 0 ≤ H j := add_nonneg (hl _) (mul_nonneg (by positivity) (hl _))
      have hP : 0 ≤ P j := List.sum_nonneg (by
        intro x hx
        obtain ⟨T,_,rfl⟩ := List.mem_map.mp hx
        exact hl _)
      rw [abs_le]
      omega
    calc
      _ ≤ ∑ j, (H j+P j) := sum_le_sum (fun j _ => hbound j)
      _ ≤ 30 := by rw [sum_add_distrib,hmassH,hmassP]; omega

end
end DLP.Round15

#print axioms DLP.Round15.short_cycle_ordinary_fill
#print axioms DLP.Round15.short_cycle_even_residual
