module

public import R11OrdinaryTwelveAbsorber

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle
open DLP.Round11

noncomputable section
open Classical

variable {V I : Type} [Fintype V]

def twelveCycleEdges (L : Fin 12 ↪ V) : Finset (Sym2 V) :=
  (univ : Finset (Fin 12)).image (fun i => s(L i,L (finRotate 12 i)))

set_option maxHeartbeats 1600000 in
/-- Place private absorbers for all expanded twelve-cycles of a
signed relation. The roots may share edges, since only the private
edge sets must be disjoint. Each private edge avoids the common root
support by using a fresh endpoint. -/
theorem switch_cycle_absorber_family (C : Complex V) {d₁ : ℝ}
    (hd : ∀ u, (1-d₁)*C.order ≤ C.degree u)
    (S : Finset V) (s : Finset I) (L : I → Fin 12 ↪ V)
    (hS : ∀ i ∈ s, ∀ j, L i j ∈ S)
    (hL : ∀ i ∈ s, ∀ j, C.graph.Adj (L i j) (L i (finRotate 12 j)))
    (hs : (S.card : ℝ)+45*s.card ≤ (1-4*d₁)*C.order) :
    ∃ A : I → Finset (Sym2 V), ∃ W : Finset V,
      S ⊆ W ∧ W.card ≤ S.card+45*s.card ∧
      (∀ i ∈ s, (A i).card ≤ 144 ∧
        IsAbsorber (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C))
          (A i) (twelveCycleEdges (L i)) ∧
        (∀ e ∈ A i, ∀ v ∈ e, v ∈ W) ∧ (∀ e ∈ A i, ∃ v ∈ e, v ∉ S)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i ∈ s, ∀ j ∈ s, Disjoint (A i) (twelveCycleEdges (L j))) := by
  have hroot (i : I) (hi : i ∈ s) (e : Sym2 V) (he : e ∈ twelveCycleEdges (L i))
      (v : V) (hv : v ∈ e) : v ∈ S := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact (Sym2.mem_iff.mp hv).elim (fun h => h.symm ▸ hS i hi _)
      (fun h => h.symm ▸ hS i hi _)
  suffices hmain : ∃ A : I → Finset (Sym2 V), ∃ W : Finset V,
      S ⊆ W ∧ W.card ≤ S.card+45*s.card ∧
      (∀ i ∈ s, (A i).card ≤ 144 ∧
        IsAbsorber (TypedEncoding.host (ordinaryComplex C)) (TypedEncoding.types (ordinaryComplex C))
          (A i) (twelveCycleEdges (L i)) ∧
        (∀ e ∈ A i, ∀ v ∈ e, v ∈ W) ∧ (∀ e ∈ A i, ∃ v ∈ e, v ∉ S)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) by
    obtain ⟨A,W,hSW,hW,hA,hdis⟩ := hmain
    refine ⟨A,W,hSW,hW,hA,hdis,fun i hi j hj => Finset.disjoint_left.mpr ?_⟩
    intro e he hj'
    obtain ⟨v,hv,hn⟩ := (hA i hi).2.2.2 e he
    exact hn (hroot j hj e hj' v hv)
  clear hroot
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,S,Subset.rfl,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one] at hs
    obtain ⟨A,W,hSW,hW,hA,hdis⟩ := ih
      (fun j hj => hS j (mem_insert_of_mem hj)) (fun j hj => hL j (mem_insert_of_mem hj))
      (by linarith)
    have hW' : (W.card : ℝ) ≤ S.card+45*s.card := by exact_mod_cast hW
    obtain ⟨J,hJ,hJabs,W',hsub,hWc,hJv,hJnew⟩ :=
      ordinary_twelve_cycle_absorber C hd (L i) (hL i (mem_insert_self _ _))
        W (fun j => hSW (hS i (mem_insert_self _ _) j)) (by linarith)
    let f := Function.update A i J
    have hnew (j : I) (hj : j ∈ s) : Disjoint J (A j) := by
      apply Finset.disjoint_left.mpr
      intro e he hprev
      obtain ⟨v,hv,hn⟩ := hJnew e he
      exact hn ((hA j hj).2.2.1 e hprev v hv)
    refine ⟨f,W',hSW.trans hsub,?_,?_,?_⟩
    · rw [card_insert_of_notMem hi]
      omega
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simp only [f,Function.update_self]
        refine ⟨hJ,hJabs,hJv,fun e he => ?_⟩
        obtain ⟨v,hv,hn⟩ := hJnew e he
        exact ⟨v,hv,fun h => hn (hSW h)⟩
      · rw [show f j = A j from Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _]
        obtain ⟨hc,hab,hv,hf⟩ := hA j hj
        exact ⟨hc,hab,fun e he v hv' => hsub (hv e he v hv'),hf⟩
    · intro j hj l hl hne
      by_cases hji : j = i
      · subst j
        simp only [f,Function.update_self,Function.update_of_ne hne.symm]
        exact hnew l ((mem_insert.mp hl).resolve_left hne.symm)
      · have hj' := (mem_insert.mp hj).resolve_left hji
        by_cases hli : l = i
        · subst l
          simp only [f,Function.update_self,Function.update_of_ne hji]
          exact (hnew j hj').symm
        · rw [show f j = A j from Function.update_of_ne hji _ _,
            show f l = A l from Function.update_of_ne hli _ _]
          exact hdis j hj' l ((mem_insert.mp hl).resolve_left hli) hne

end
end DLP.Round14

#print axioms DLP.Round14.switch_cycle_absorber_family
