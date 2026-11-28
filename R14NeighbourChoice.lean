module

public import R14Layers
public import R14PairAvoidance

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Avoiding prescribed partner vertices and prescribed partner edges
costs at most three images of each of the corresponding finite sets. -/
theorem choose_robust_neighbour (C : Complex V) (T : Finset V) (U : Finset (Finset V))
    (W : Finset V) (E : Finset (Sym2 V))
    (hU : U ⊆ robustPartners C T)
    (hbudget : T.card*(W.card*Fintype.card V+E.card) < U.card) :
    ∃ a b c y z : V, T = {a,b,c} ∧ ({a,y,z} : Finset V) ∈ U ∧
      [a,b,c,y,z].Nodup ∧ C.order/10000 ≤ (pairWitnesses C a b c y z).card ∧
      y ∉ W ∧ z ∉ W ∧ s(y,z) ∉ E := by
  let A := (T ×ˢ W ×ˢ (univ : Finset V)).image (fun p => ({p.1,p.2.1,p.2.2} : Finset V))
  let B := (T ×ˢ E).image (fun p => insert p.1 p.2.toFinset)
  have hA : A.card ≤ T.card*(W.card*Fintype.card V) := by
    have h := card_image_le (s := T ×ˢ W ×ˢ (univ : Finset V))
      (f := fun p => ({p.1,p.2.1,p.2.2} : Finset V))
    simpa [A,card_product] using h
  have hB : B.card ≤ T.card*E.card := by
    have h := card_image_le (s := T ×ˢ E) (f := fun p => insert p.1 p.2.toFinset)
    simpa [B,card_product] using h
  have hbad : (A ∪ B).card < U.card :=
    lt_of_le_of_lt ((card_union_le A B).trans (by simpa [Nat.mul_add] using add_le_add hA hB))
      hbudget
  obtain ⟨Q,hQU,hQ⟩ := exists_mem_notMem_of_card_lt_card hbad
  obtain ⟨a,b,c,y,z,hT,hQ',hroot,hw⟩ := (mem_filter.mp (hU hQU)).2
  have ha : a ∈ T := by simp [hT]
  have hy : y ∉ W := by
    intro h
    apply hQ
    exact mem_union_left _ (mem_image.mpr ⟨(a,y,z),
      mem_product.mpr ⟨ha,mem_product.mpr ⟨h,mem_univ _⟩⟩,hQ'.symm⟩)
  have hz : z ∉ W := by
    intro h
    apply hQ
    exact mem_union_left _ (mem_image.mpr ⟨(a,z,y),
      mem_product.mpr ⟨ha,mem_product.mpr ⟨h,mem_univ _⟩⟩,by
        rw [hQ']
        ext v
        simp only [mem_insert,mem_singleton]
        tauto⟩)
  have he : s(y,z) ∉ E := by
    intro h
    apply hQ
    exact mem_union_right _ (mem_image.mpr ⟨(a,s(y,z)),mem_product.mpr ⟨ha,h⟩,
      by simpa only [Sym2.toFinset_mk_eq] using hQ'.symm⟩)
  exact ⟨a,b,c,y,z,hT,hQ' ▸ hQU,hroot,hw,hy,hz,he⟩

/-- Select and place a robust neighbour with its three root edges and
the six private edges outside the protected graph. -/
theorem place_robust_neighbour_vertices (C : Complex V) (D : SimpleGraph V) [DecidableRel D.Adj]
    (T : Finset V) (U : Finset (Finset V)) (S : Finset V) (d : ℕ)
    (hU : U ⊆ robustPartners C T) (hD : ∀ u, (D.neighborFinset u).card ≤ d)
    (hbudget : T.card*((S ∪ T.biUnion (fun u => D.neighborFinset u)).card*Fintype.card V+D.edgeFinset.card)
      < U.card)
    (hwitness : ((S.card+4*d : ℕ) : ℝ) < C.order/10000) :
    ∃ Q ∈ U, ∃ J : Finset (Sym2 V), J.card = 6 ∧
      Disjoint J D.edgeFinset ∧ Disjoint (triEdges Q) D.edgeFinset ∧
      Disjoint (triEdges T) (triEdges Q) ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J (triEdges T ∪ triEdges Q) ∧
      (∀ v ∈ Q, v ∈ T ∨ v ∉ S) ∧ (∀ e ∈ J, ∀ v ∈ e, v ∈ T ∨ v ∉ S) := by
  let W := S ∪ T.biUnion (fun u => D.neighborFinset u)
  obtain ⟨a,b,c,y,z,hT,hQ,hroots,hw,hy,hz,he⟩ :=
    choose_robust_neighbour C T U W D.edgeFinset hU hbudget
  have havoid {u v : V} (hu : u ∈ T) (hv : v ∉ W) : ¬D.Adj u v := by
    intro hadj
    exact hv (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,(D.mem_neighborFinset u v).mpr hadj⟩))
  have hbudget' : S.card+4*d < (pairWitnesses C a b c y z).card := by
    exact_mod_cast hwitness.trans_le hw
  obtain ⟨x,_,hxS,hcard,hJD,habs⟩ := pair_gadget_avoiding_explicit C D S hD hbudget' hroots
    (havoid (by simp [hT]) hz) (havoid (by simp [hT]) hy)
  let J := pairPrivateEdges b c x y z
  have hrootfacts : a ≠ y ∧ a ≠ z ∧ y ≠ z ∧ b ≠ y ∧ b ≠ z ∧ c ≠ y ∧ c ≠ z := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true] at hroots
    tauto
  obtain ⟨hay,haz,hyz,hby,hbz,hcy,hcz⟩ := hrootfacts
  have hQD : Disjoint (triEdges ({a,y,z} : Finset V)) D.edgeFinset := by
    apply Finset.disjoint_left.mpr
    intro e hp heD
    have ha : a ∈ T := by simp [hT]
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu,hv,hn⟩ := mem_triEdges.mp hp
      have hadj := mem_edgeFinset.mp heD
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals first
        | exact hn rfl
        | exact havoid ha hy hadj
        | exact havoid ha hy hadj.symm
        | exact havoid ha hz hadj
        | exact havoid ha hz hadj.symm
        | exact he (mem_edgeFinset.mpr hadj)
        | exact he (mem_edgeFinset.mpr hadj.symm)
  refine ⟨{a,y,z},hQ,J,hcard,hJD,hQD,?_,?_,?_,?_⟩
  · rw [hT]
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu,hv,hn⟩ := mem_triEdges.mp h₁
      obtain ⟨hu',hv',_⟩ := mem_triEdges.mp h₂
      simp only [mem_insert,mem_singleton] at hu hv hu' hv'
      have hua : u = a := by
        rcases hu' with h | rfl | rfl
        · exact h
        · exact (by simpa [hay.symm,hby.symm,hcy.symm] using hu : False).elim
        · exact (by simpa [haz.symm,hbz.symm,hcz.symm] using hu : False).elim
      have hva : v = a := by
        rcases hv' with h | rfl | rfl
        · exact h
        · exact (by simpa [hay.symm,hby.symm,hcy.symm] using hv : False).elim
        · exact (by simpa [haz.symm,hbz.symm,hcz.symm] using hv : False).elim
      exact hn (hua.trans hva.symm)
  · simpa only [hT] using habs
  · intro v hv
    have hyS : y ∉ S := fun h => hy (mem_union_left _ h)
    have hzS : z ∉ S := fun h => hz (mem_union_left _ h)
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl (by simp [hT])
    · exact Or.inr hyS
    · exact Or.inr hzS
  · intro e he v hv
    have hyS : y ∉ S := fun h => hy (mem_union_left _ h)
    have hzS : z ∉ S := fun h => hz (mem_union_left _ h)
    simp only [J,pairPrivateEdges,mem_insert,mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [Sym2.mem_iff] at hv <;> rcases hv with rfl | rfl <;>
      first | exact Or.inr hxS | exact Or.inr hyS | exact Or.inr hzS |
        exact Or.inl (by simp [hT])

theorem place_robust_neighbour (C : Complex V) (D : SimpleGraph V) [DecidableRel D.Adj]
    (T : Finset V) (U : Finset (Finset V)) (S : Finset V) (d : ℕ)
    (hU : U ⊆ robustPartners C T) (hD : ∀ u, (D.neighborFinset u).card ≤ d)
    (hbudget : T.card*((S ∪ T.biUnion (fun u => D.neighborFinset u)).card*Fintype.card V+D.edgeFinset.card)
      < U.card)
    (hwitness : ((S.card+4*d : ℕ) : ℝ) < C.order/10000) :
    ∃ Q ∈ U, ∃ J : Finset (Sym2 V), J.card = 6 ∧
      Disjoint J D.edgeFinset ∧ Disjoint (triEdges Q) D.edgeFinset ∧
      Disjoint (triEdges T) (triEdges Q) ∧
      IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J (triEdges T ∪ triEdges Q) := by
  obtain ⟨Q,hQ,J,hcard,hJD,hQD,hTQ,habs,_⟩ :=
    place_robust_neighbour_vertices C D T U S d hU hD hbudget hwitness
  exact ⟨Q,hQ,J,hcard,hJD,hQD,hTQ,habs⟩

end
end DLP.Round14

#print axioms DLP.Round14.choose_robust_neighbour
#print axioms DLP.Round14.place_robust_neighbour
#print axioms DLP.Round14.place_robust_neighbour_vertices
