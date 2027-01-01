module

public import R11LocalEventIndependence
public import DLP.ComplexIncidence

@[expose] public section

namespace DLP.Round11
open Finset

noncomputable section
open Classical

variable {V : Type*}

def reserveSides (u v w : V) : Finset (Sym2 V) := {s(u,w),s(v,w)}

/-- Two reserved sides can collide only at an identical apex for
root edges with a common endpoint, or by exchanging a root and an apex
for disjoint root edges. -/
theorem reserve_conflict_cases (X L : Finset (Sym2 V)) (hXL : Disjoint X L)
    {u v w a b z : V} (h₁ : reserveSides u v w ⊆ X) (hwu : w ≠ u) (hwv : w ≠ v)
    (hf : s(a,b) ∈ L) (hconf : ¬Disjoint (reserveSides u v w) (reserveSides a b z)) :
    ((u ∈ s(a,b) ∨ v ∈ s(a,b)) ∧ z = w) ∨
      ((¬(u ∈ s(a,b) ∨ v ∈ s(a,b))) ∧ w ∈ s(a,b) ∧ (z = u ∨ z = v)) := by
  have hcross (r : V) (hr : r = u ∨ r = v) (h : s(r,w) ∈ reserveSides a b z) :
      ((u ∈ s(a,b) ∨ v ∈ s(a,b)) ∧ z = w) ∨
        ((¬(u ∈ s(a,b) ∨ v ∈ s(a,b))) ∧ w ∈ s(a,b) ∧ (z = u ∨ z = v)) := by
    simp only [reserveSides,mem_insert,mem_singleton,Sym2.eq_iff] at h
    rcases h with (⟨hra,hwz⟩ | ⟨hrz,hwa⟩) | (⟨hrb,hwz⟩ | ⟨hrz,hwb⟩)
    · exact Or.inl ⟨hr.elim (fun h => Or.inl (Sym2.mem_iff.mpr (Or.inl (h.symm.trans hra))))
        (fun h => Or.inr (Sym2.mem_iff.mpr (Or.inl (h.symm.trans hra)))),hwz.symm⟩
    · subst a
      refine Or.inr ⟨?_,by simp,by rw [← hrz]; exact hr⟩
      intro hshare
      simp only [Sym2.mem_iff] at hshare
      rcases hshare with (huw | hub) | (hvw | hvb)
      · exact hwu huw.symm
      · have he : s(w,b) = s(u,w) := Sym2.eq_iff.mpr (Or.inr ⟨rfl,hub.symm⟩)
        exact Finset.disjoint_left.mp hXL (h₁ (by rw [he]; simp [reserveSides])) hf
      · exact hwv hvw.symm
      · have he : s(w,b) = s(v,w) := Sym2.eq_iff.mpr (Or.inr ⟨rfl,hvb.symm⟩)
        exact Finset.disjoint_left.mp hXL (h₁ (by rw [he]; simp [reserveSides])) hf
    · exact Or.inl ⟨hr.elim (fun h => Or.inl (Sym2.mem_iff.mpr (Or.inr (h.symm.trans hrb))))
        (fun h => Or.inr (Sym2.mem_iff.mpr (Or.inr (h.symm.trans hrb)))),hwz.symm⟩
    · subst b
      refine Or.inr ⟨?_,by simp,by rw [← hrz]; exact hr⟩
      intro hshare
      simp only [Sym2.mem_iff] at hshare
      rcases hshare with (hua | huw) | (hva | hvw)
      · exact Finset.disjoint_left.mp hXL (h₁ (by simp [reserveSides,hua])) hf
      · exact hwu huw.symm
      · exact Finset.disjoint_left.mp hXL (h₁ (by simp [reserveSides,hva])) hf
      · exact hwv hvw.symm
  obtain ⟨e,he,he'⟩ := not_disjoint_iff.mp hconf
  simp only [reserveSides,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl
  · exact hcross u (Or.inl rfl) he'
  · exact hcross v (Or.inr rfl) he'

set_option maxHeartbeats 2200000 in
/-- With one apex fixed, the total conditional conflict mass is at
most `4D/K`. The two possible classes use at most `2D` and `D` root
edges, and at most one and two choices respectively. -/
theorem cover_conditional_conflicts {V : Type*} (X L : Finset (Sym2 V)) (hXL : Disjoint X L)
    (u v : Sym2 V → V) (hlabel : ∀ e ∈ L, s(u e,v e) = e)
    (candidate : Sym2 V → Finset V) (μ : Sym2 V → V → ℝ) (D : ℕ) {K : ℝ} (hK : 0 < K)
    (hdeg : ∀ a : V, (L.filter (fun f => a ∈ f)).card ≤ D)
    (hμ : ∀ f ∈ L, ∀ z ∈ candidate f, μ f z ≤ 1/K)
    {e : Sym2 V} {w : V} (hwu : w ≠ u e) (hwv : w ≠ v e)
    (hw : reserveSides (u e) (v e) w ⊆ X) :
    (∑ f ∈ L, ∑ z ∈ candidate f,
      if ¬Disjoint (reserveSides (u e) (v e) w) (reserveSides (u f) (v f) z) then μ f z else 0) ≤ 4*D/K := by
  let S := reserveSides (u e) (v e) w
  let clash (f : Sym2 V) (z : V) := ¬Disjoint S (reserveSides (u f) (v f) z)
  let share (f : Sym2 V) := u e ∈ f ∨ v e ∈ f
  let B (f : Sym2 V) := (candidate f).filter (clash f)
  have hcase (f : Sym2 V) (hf : f ∈ L) (z : V) (hz : z ∈ B f) :
      (share f ∧ z = w) ∨ (¬share f ∧ w ∈ f ∧ (z = u e ∨ z = v e)) := by
    have hf' := hlabel f hf
    have hff : s(u f,v f) ∈ L := by rw [hf']; exact hf
    have hh := reserve_conflict_cases X L hXL hw hwu hwv hff (mem_filter.mp hz).2
    simpa only [hf',share] using hh
  have hsum (f : Sym2 V) (hf : f ∈ L) :
    (∑ z ∈ B f, μ f z) ≤ (if share f then 1/K else 0) + (if w ∈ f then 2/K else 0) := by
    have hsimple : (∑ z ∈ B f, μ f z) ≤ ((B f).card : ℝ)*(1/K) := by
      exact (sum_le_sum (fun z hz => hμ f hf z (mem_filter.mp hz).1)).trans (by simp [nsmul_eq_mul,B])
    by_cases hsh : share f
    · have hb : B f ⊆ {w} := by
        intro z hz
        exact mem_singleton.mpr (((hcase f hf z hz).resolve_right (fun hh => hh.1 hsh)).2)
      have hc : (B f).card ≤ 1 := (card_le_card hb).trans (by simp)
      rw [ite_eq_left hsh]
      have h' := mul_le_mul_of_nonneg_right (by exact_mod_cast hc : ((B f).card : ℝ) ≤ 1)
        (one_div_nonneg.mpr hK.le)
      exact hsimple.trans (by simpa only [one_mul] using h'.trans (le_add_of_nonneg_right (by split_ifs <;> positivity)))
    · rw [ite_eq_right hsh,zero_add]
      by_cases hmem : w ∈ f
      · have hb : B f ⊆ {u e,v e} := by
          intro z hz
          rcases ((hcase f hf z hz).resolve_left (fun hh => hsh hh.1)).2.2 with h | h
          · simp [h]
          · simp [h]
        have hc : (B f).card ≤ 2 := (card_le_card hb).trans ((card_insert_le _ _).trans (by simp))
        rw [ite_eq_left hmem]
        have h' := mul_le_mul_of_nonneg_right (by exact_mod_cast hc : ((B f).card : ℝ) ≤ 2)
          (one_div_nonneg.mpr hK.le)
        exact hsimple.trans (by simpa only [mul_one_div] using h')
      · have hb : B f = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          exact hmem (((hcase f hf z hz).resolve_left (fun hh => hsh hh.1)).2.1)
        simp [hb,hmem]
  have hshare : (L.filter share).card ≤ 2*D := by
    have he : L.filter share = (L.filter (fun f => u e ∈ f)) ∪ (L.filter (fun f => v e ∈ f)) := by
      ext f
      simp only [mem_filter,mem_union,share]
      tauto
    rw [he]
    have hu := hdeg (u e)
    have hv := hdeg (v e)
    exact (card_union_le _ _).trans (by omega : _ ≤ 2*D)
  change (∑ f ∈ L, ∑ z ∈ candidate f, if clash f z then μ f z else 0) ≤ _
  have hfold : (∑ f ∈ L, ∑ z ∈ candidate f, if clash f z then μ f z else 0) =
      ∑ f ∈ L, ∑ z ∈ B f, μ f z := by
    apply sum_congr rfl
    intro f _
    exact (sum_filter (s := candidate f) (clash f) (μ f)).symm
  rw [hfold]
  calc
    _ ≤ ∑ f ∈ L, ((if share f then 1/K else 0) + (if w ∈ f then 2/K else 0)) :=
      sum_le_sum (fun f hf => hsum f hf)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,← sum_filter]
      simp only [sum_const,nsmul_eq_mul]
      have h₁ : ((L.filter share).card : ℝ) ≤ 2*D := by exact_mod_cast hshare
      have h₂ : ((L.filter (fun f => w ∈ f)).card : ℝ) ≤ D := by exact_mod_cast hdeg w
      have ha := add_le_add (mul_le_mul_of_nonneg_right h₁ (one_div_nonneg.mpr hK.le))
        (mul_le_mul_of_nonneg_right h₂ (by positivity : (0 : ℝ) ≤ 2/K))
      convert ha using 1 <;> ring

end
end DLP.Round11

#print axioms DLP.Round11.reserve_conflict_cases
#print axioms DLP.Round11.cover_conditional_conflicts
