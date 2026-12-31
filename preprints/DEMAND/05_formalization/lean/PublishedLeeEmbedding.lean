module

public import PublishedLeeInputs

@[expose] public section

noncomputable section
namespace DLP.Published.Lee
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem common_links_list (C : Complex V) {ε : ℝ} (pairs : List (V × V))
    (h : ∀ p ∈ pairs, (3/4 + ε) * C.order ≤ ((C.link p.1 p.2).card : ℝ)) :
    (1 - (pairs.length : ℝ) * (1/4 - ε)) * C.order ≤
      ((univ.filter fun x => ∀ p ∈ pairs, C.Tri p.1 p.2 x).card : ℝ) := by
  induction pairs with
  | nil => simp [Complex.order]
  | cons p ps ih =>
    rw [show (univ.filter fun x => ∀ q ∈ p :: ps, C.Tri q.1 q.2 x) =
      C.link p.1 p.2 ∩ (univ.filter fun x => ∀ q ∈ ps, C.Tri q.1 q.2 x) by ext x; simp]
    have hsub := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hcut := card_inter_lower (C.link p.1 p.2) (univ.filter fun x => ∀ q ∈ ps, C.Tri q.1 q.2 x)
    have hp := h p (List.mem_cons_self ..)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    unfold Complex.order at *
    nlinarith only [hsub, hcut, hp]

theorem exists_common_links_list (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (pairs : List (V × V)) (hlength : pairs.length ≤ 4)
    (h : ∀ p ∈ pairs, (3/4 + ε) * C.order ≤ ((C.link p.1 p.2).card : ℝ))
    (used : Finset V) (hused : (used.card : ℝ) < 4 * ε * C.order) :
    ∃ x ∉ used, ∀ p ∈ pairs, C.Tri p.1 p.2 x := by
  have hlen : (pairs.length : ℝ) ≤ 4 := by exact_mod_cast hlength
  have hm := mul_le_mul_of_nonneg_right hlen (sub_nonneg.mpr hε)
  have hcoef : 4 * ε ≤ 1 - (pairs.length : ℝ) * (1/4 - ε) := by linarith
  have hb := (mul_le_mul_of_nonneg_right hcoef C.order_nonneg).trans (common_links_list C pairs h)
  have hcard : used.card < (univ.filter fun x => ∀ p ∈ pairs, C.Tri p.1 p.2 x).card := by
    exact_mod_cast hused.trans_le hb
  obtain ⟨x, hx, hxused⟩ := not_subset.mp fun hs => (not_le_of_gt hcard) (card_le_card hs)
  exact ⟨x, hxused, (mem_filter.mp hx).2⟩

/-- Embed a fixed ordering of the extra vertices of a rooted template. At vertex
`j`, `pairs j` prescribes the faces with two endpoints among earlier vertices. -/
theorem embed_rooted_order (C : Complex V) {ε : ℝ} (hε : ε ≤ 1/4)
    (hlink : ∀ u v, u ≠ v → (3/4 + ε) * C.order ≤ ((C.link u v).card : ℝ))
    {r k : ℕ} (hrk : r ≤ k) (root : Fin r ↪ V) (blocked : Finset V)
    (hbudget : ((blocked.card + k : ℕ) : ℝ) ≤ 4 * ε * C.order)
    (pairs : ∀ j : ℕ, List (Fin j × Fin j)) (hsize : ∀ j, (pairs j).length ≤ 4)
    (hpair : ∀ j p, p ∈ pairs j → p.1 ≠ p.2) :
    ∃ f : Fin k ↪ V, (∀ i : Fin r, f (Fin.castLE hrk i) = root i) ∧
      ∀ j (hjr : r ≤ j) (hjk : j < k), f ⟨j, hjk⟩ ∉ blocked ∧
        ∀ p ∈ pairs j, C.Tri (f (Fin.castLE hjk.le p.1)) (f (Fin.castLE hjk.le p.2)) (f ⟨j, hjk⟩) := by
  induction k, hrk using Nat.le_induction with
  | base =>
    exact ⟨root, fun _ => rfl, fun j hjr hjk => (Nat.not_lt_of_ge hjr hjk).elim⟩
  | succ k hrk ih =>
    have hlt : ((blocked.card + k : ℕ) : ℝ) < ((blocked.card + (k+1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : blocked.card+k < blocked.card+(k+1))
    have hsmall := hlt.trans_le hbudget
    obtain ⟨f, hroot, hf⟩ := ih hsmall.le
    let used := blocked ∪ univ.map f
    have hused : (used.card : ℝ) < 4 * ε * C.order := by
      have hc : used.card ≤ blocked.card + univ.card (α := Fin k) := by
        simpa only [used, card_map] using card_union_le blocked (univ.map f)
      rw [card_univ, Fintype.card_fin] at hc
      exact (show (used.card : ℝ) ≤ ((blocked.card+k : ℕ) : ℝ) by exact_mod_cast hc).trans_lt hsmall
    let next := (pairs k).map fun p => (f p.1, f p.2)
    have hnext : ∀ p ∈ next, (3/4 + ε) * C.order ≤ ((C.link p.1 p.2).card : ℝ) := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hlink _ _ (fun he => hpair k q hq (f.injective he))
    obtain ⟨x, hx, htri⟩ := exists_common_links_list C hε next (by simpa [next] using hsize k) hnext used hused
    have hxrange : x ∉ Set.range f := by
      rintro ⟨i, rfl⟩
      exact hx (mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, rfl⟩))
    let g := Fin.Embedding.snoc f hxrange
    have hkeep (i : Fin (k+1)) (hi : i.val < k) : g i = f ⟨i.val, hi⟩ := by
      calc
        g i = g (⟨i.val, hi⟩ : Fin k).castSucc := congrArg g (Fin.ext rfl)
        _ = _ := Fin.Embedding.snoc_castSucc
    refine ⟨g, fun i => ?_, fun j hjr hjk => ?_⟩
    · rw [hkeep _ ((Fin.castLE hrk i).isLt)]
      exact hroot i
    · rcases (Nat.lt_succ_iff.mp hjk).lt_or_eq with hj | he
      · rw [hkeep ⟨j, hjk⟩ hj]
        refine ⟨(hf j hjr hj).1, ?_⟩
        intro p hp
        rw [hkeep (Fin.castLE hjk.le p.1) (p.1.isLt.trans hj),
          hkeep (Fin.castLE hjk.le p.2) (p.2.isLt.trans hj)]
        exact (hf j hjr hj).2 p hp
      · subst j
        have hlast : g ⟨k, hjk⟩ = x := by
          calc
            g ⟨k, hjk⟩ = g (Fin.last k) := congrArg g (Fin.ext rfl)
            _ = _ := Fin.Embedding.snoc_last
        constructor
        · rw [hlast]
          exact fun h => hx (mem_union_left _ h)
        · intro p hp
          rw [hkeep (Fin.castLE hjk.le p.1) p.1.isLt, hkeep (Fin.castLE hjk.le p.2) p.2.isLt, hlast]
          exact htri _ (List.mem_map_of_mem hp)

end DLP.Published.Lee

#print axioms DLP.Published.Lee.exists_common_links_list
#print axioms DLP.Published.Lee.embed_rooted_order
