module

public import R14BoundedPieceFamily
public import R14SingleAbsorber
public import R14D2Absorber
public import R14D2Partner

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle

noncomputable section
open Classical

variable {V : Type} {I : Type*} [Fintype V]

/-- Install all the soft entries of the ordinary catalogue. -/
theorem place_soft_catalogue (C : Complex V) (hn : 0 < C.order)
    (W : Finset (Finset V)) (hW : W ⊆ absorbableLayer C 4)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d R K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (W.filter (fun T => w ∈ T)).card ≤ R)
    (hcap : 72*W.card ≤ K*B) (hsmall : (B : ℝ)+d+36*(R+K)+36 ≤ C.order/10^9) :
    ∃ J : Finset V → Finset (Sym2 V),
      (∀ T ∈ W, (J T).card ≤ 36 ∧ Disjoint (J T) D.edgeFinset ∧
        IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (J T) (triEdges T)) ∧
      (W : Set (Finset V)).PairwiseDisjoint J ∧
      ∀ w, ((protectEdges D (W.biUnion J)).neighborFinset w).card ≤ d+36*(R+K) := by
  refine place_bounded_piece_family W id (fun T J => IsAbsorber
    (TypedEncoding.host C) (TypedEncoding.types C) J (triEdges T)) D d R K B 36 hK hD hR hcap ?_
  intro T hT used _ S hdeg hS
  have hs : ((S.card+(d+36*(R+K))+9*4 : ℕ) : ℝ) ≤ C.order/10^9 := by
    have hc : (S.card : ℝ) ≤ B := by exact_mod_cast hS
    push_cast
    linarith
  obtain ⟨J,hJ,hsep,habs,hv⟩ := layer_single_absorber C hn 4 T (hW hT) used S _ hdeg hs
  exact ⟨J,hJ,hsep,habs,absorber_edges_no_loops habs,hv⟩

/-- A hard catalogue entry pays for a private pair gadget and a
terminal. The terminal is covered by the gadget precisely in ON mode. -/
def HardCataloguePiece (C : Complex V) (T : Finset V) (E : Finset (Sym2 V)) : Prop :=
  ∃ U ∈ hardLayer C 2, ∃ J : Finset (Sym2 V), E = J ∪ triEdges U ∧
    IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) J (triEdges T ∪ triEdges U)

/-- Install the hard catalogue entries, including their distinct
terminals, while charging all auxiliary vertices to the same cap. -/
theorem place_hard_catalogue (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (W : Finset (Finset V)) (hW : W ⊆ hardLayer C 4)
    (D : SimpleGraph V) [DecidableRel D.Adj] (d R K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (W.filter (fun T => w ∈ T)).card ≤ R)
    (hcap : 18*W.card ≤ K*B) (hsmall : (B : ℝ)+d+9*(R+K) ≤ C.order/10^9) :
    ∃ J : Finset V → Finset (Sym2 V),
      (∀ T ∈ W, (J T).card ≤ 9 ∧ Disjoint (J T) D.edgeFinset ∧ HardCataloguePiece C T (J T)) ∧
      (W : Set (Finset V)).PairwiseDisjoint J ∧
      ∀ w, ((protectEdges D (W.biUnion J)).neighborFinset w).card ≤ d+9*(R+K) := by
  refine place_bounded_piece_family W id (HardCataloguePiece C) D d R K B 9 hK hD hR hcap ?_
  intro T hT used _ S hdeg hS
  have hTh := hW hT
  have hcard := (mem_cliqueFinset_iff.mp (mem_sdiff.mp hTh).1).card_eq
  have hs : ((S.card+(d+9*(R+K)) : ℕ) : ℝ) ≤ C.order/10^9 := by
    have hc : (S.card : ℝ) ≤ B := by exact_mod_cast hS
    push_cast
    linarith
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp hcard
  obtain ⟨y,z,_,_,hyS,hzS,hU,hUD,J,hJ,hJD,habs,hJV⟩ :=
    hard_choose_previous_partner C 3 hd h₂ hreg hn used S {a,b,c} hdeg hs
      (hcard.le.trans (by decide)) hTh Subset.rfl
  let U : Finset V := {a,y,z}
  have hU2 : U ∈ hardLayer C 2 := mem_sdiff.mpr ⟨(mem_sdiff.mp hU).1,
    fun h => (mem_sdiff.mp hU).2 (absorbableLayer_step C 2 h)⟩
  have hUc := card_triEdges_three (mem_cliqueFinset_iff.mp (mem_sdiff.mp hU).1).card_eq
  refine ⟨J ∪ triEdges U,(card_union_le _ _).trans (by rw [hJ,hUc]),
    disjoint_union_left.mpr ⟨hJD,hUD⟩,⟨U,hU2,J,rfl,habs⟩,?_,?_⟩
  · intro e he
    exact (mem_union.mp he).elim (absorber_edges_no_loops habs e) (triEdges_no_loops U e)
  · intro e he w hw
    rcases mem_union.mp he with h | h
    · exact hJV e h w hw
    · have hz := mem_of_mem_triEdges h hw
      simp only [U,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr hyS
      · exact Or.inr hzS

/-- Install independent interface triangles before the bank pairs. -/
theorem place_bank_interfaces (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₂ : 0 ≤ d₂) (hreg : 637*d₁+500*d₂ ≤ 137)
    (hn : 1000 ≤ C.order) (hhard : (hardLayer C 4).Nonempty)
    (W : Finset I) (D : SimpleGraph V) [DecidableRel D.Adj] (d K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hcap : 6*W.card ≤ K*B) (hsmall : (B : ℝ)+d+3*K ≤ C.order/10^9) :
    ∃ J : I → Finset (Sym2 V),
      (∀ i ∈ W, (J i).card ≤ 3 ∧ Disjoint (J i) D.edgeFinset ∧
        ∃ T ∈ hardLayer C 2, J i = triEdges T) ∧
      (W : Set I).PairwiseDisjoint J ∧
      ∀ w, ((protectEdges D (W.biUnion J)).neighborFinset w).card ≤ d+3*K := by
  simpa only [zero_add] using
    (place_bounded_piece_family W (fun _ => ∅) (fun _ J => ∃ T ∈ hardLayer C 2, J = triEdges T)
      D d 0 K B 3 hK hD (by simp) hcap (by
        intro i hi used _ S hdeg hS
        have hs : ((S.card+(d+3*K) : ℕ) : ℝ) ≤ C.order/10^9 := by
          have hc : (S.card : ℝ) ≤ B := by exact_mod_cast hS
          push_cast
          linarith
        obtain ⟨T,hT,hTS,hTD⟩ := fresh_hard_layer_two C hd h₂ hreg hn hhard S used
          (fun w => by simpa using hdeg w) hs
        refine ⟨triEdges T,(card_triEdges_three (mem_cliqueFinset_iff.mp (mem_sdiff.mp hT).1).card_eq).le,
          hTD,⟨T,hT,rfl⟩,triEdges_no_loops T,?_⟩
        intro e he w hw
        exact Or.inr (Finset.disjoint_left.mp hTS (mem_of_mem_triEdges he hw))))

/-- Install all bank pair gadgets after their terminal and interface
roots have been marked protected. Root pairs may recur across cells. -/
theorem place_bank_pairs (C : Complex V) {d₁ d₂ : ℝ}
    (hd : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (hreg : 637*d₁+500*d₂ ≤ 137) (hn : 100000 ≤ C.order)
    (W : Finset I) (F G : I → Finset V)
    (hroot : ∀ i ∈ W, F i ∈ hardLayer C 2 ∧ G i ∈ hardLayer C 2 ∧ Disjoint (triEdges (F i)) (triEdges (G i)))
    (D : SimpleGraph V) [DecidableRel D.Adj] (d R K B : ℕ) (hK : 0 < K)
    (hD : ∀ w, (D.neighborFinset w).card ≤ d)
    (hR : ∀ w, (W.filter (fun i => w ∈ F i ∪ G i)).card ≤ R)
    (hcap : 120*W.card ≤ K*B) (hsmall : (B : ℝ)+d+60*(R+K)+54 ≤ C.order/10^9) :
    ∃ J : I → Finset (Sym2 V),
      (∀ i ∈ W, (J i).card ≤ 60 ∧ Disjoint (J i) D.edgeFinset ∧
        IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) (J i) (triEdges (F i) ∪ triEdges (G i))) ∧
      (W : Set I).PairwiseDisjoint J ∧
      ∀ w, ((protectEdges D (W.biUnion J)).neighborFinset w).card ≤ d+60*(R+K) := by
  refine place_bounded_piece_family W (fun i => F i ∪ G i) (fun i J => IsAbsorber
    (TypedEncoding.host C) (TypedEncoding.types C) J (triEdges (F i) ∪ triEdges (G i))) D d R K B 60 hK hD hR hcap ?_
  intro i hi used _ S hdeg hS
  have hs : ((S.card+(d+60*(R+K))+54 : ℕ) : ℝ) ≤ C.order/10^9 := by
    have hc : (S.card : ℝ) ≤ B := by exact_mod_cast hS
    push_cast
    linarith
  obtain ⟨hF,hG,hFG⟩ := hroot i hi
  obtain ⟨J,hJ,hsep,habs,hv⟩ := d2_pair_absorber C hd h₁ h₂ hreg hn used S hdeg hs hF hG hFG
  exact ⟨J,hJ,hsep,habs,absorber_edges_no_loops habs,hv⟩

end
end DLP.Round14

#print axioms DLP.Round14.place_soft_catalogue
#print axioms DLP.Round14.place_hard_catalogue
#print axioms DLP.Round14.place_bank_interfaces
#print axioms DLP.Round14.place_bank_pairs
