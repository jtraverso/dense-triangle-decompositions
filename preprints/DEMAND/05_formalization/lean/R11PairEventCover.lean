module

public import R11LocalEventIndependence

@[expose] public section

namespace DLP.Round11
open Finset Pseudorandom

set_option maxHeartbeats 2300000 in
/-- Pair conflicts admit a supported conflict-free assignment when
the total probability of conflicts incident to any one coordinate
is at most `1/8`. The event index uses one orientation per pair. -/
theorem pair_conflict_free_choice {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
    {p : ι → Ω → ℝ} (hp : IsPMF p) (bad : ι → ι → Ω → Ω → Prop)
    (hsymm : ∀ i j a b, bad i j a b ↔ bad j i b a)
    (hinc : ∀ i, (∑ j ∈ (univ : Finset ι).erase i, pProb p (fun ω => bad i j (ω i) (ω j))) ≤ 1/8) :
    ∃ ω : ι → Ω, (∀ i, 0 < p i (ω i)) ∧ ∀ i j, i ≠ j → ¬bad i j (ω i) (ω j) := by
  classical
  let rank := Fintype.equivFin ι
  let events := (univ : Finset (ι × ι)).filter (fun e => rank e.1 < rank e.2)
  let event (e : ι × ι) (ω : ι → Ω) := bad e.1 e.2 (ω e.1) (ω e.2)
  let S (e : ι × ι) : Finset ι := {e.1,e.2}
  let q (e : ι × ι) := pProb p (event e)
  let inc (i : ι) := events.filter (fun e => i ∈ S e)
  have hq (e : ι × ι) : 0 ≤ q e := pProb_nonneg hp _
  have hrs (e : ι × ι) (he : e ∈ events) : rank e.1 < rank e.2 := (mem_filter.mp he).2
  have hincident (i : ι) : (∑ e ∈ inc i, q e) ≤ 1/8 := by
    let other (e : ι × ι) := if e.1 = i then e.2 else e.1
    let qi (j : ι) := pProb p (fun ω => bad i j (ω i) (ω j))
    have hmem (e : ι × ι) (he : e ∈ inc i) : i = e.1 ∨ i = e.2 := by
      simpa only [S,mem_insert,mem_singleton] using (mem_filter.mp he).2
    have hother (e : ι × ι) (he : e ∈ inc i) : other e ≠ i := by
      have hh := hrs e (mem_filter.mp he).1
      rcases hmem e he with h | h
      · rw [show other e = e.2 by simp [other,h.symm]]
        exact fun h' => hh.ne (congrArg rank (h.symm.trans h'.symm))
      · have hn : e.1 ≠ i := fun hh' => hh.ne (congrArg rank (hh'.trans h))
        simpa only [other,ite_eq_right hn] using hn
    have hinj : Set.InjOn other (inc i : Set (ι × ι)) := by
      intro e he f hf hef
      have hr₁ := hrs e (mem_filter.mp he).1
      have hr₂ := hrs f (mem_filter.mp hf).1
      by_cases he' : e.1 = i <;> by_cases hf' : f.1 = i
      · exact Prod.ext (he'.trans hf'.symm) (by simpa only [other,ite_eq_left he',ite_eq_left hf'] using hef)
      · have h₂ := (hmem f hf).resolve_left (Ne.symm hf')
        have h₁ : e.2 = f.1 := by simpa only [other,ite_eq_left he',ite_eq_right hf'] using hef
        rw [he',h₁] at hr₁
        rw [← h₂] at hr₂
        exact (hr₁.not_gt hr₂).elim
      · have h₂ := (hmem e he).resolve_left (Ne.symm he')
        have h₁ : e.1 = f.2 := by simpa only [other,ite_eq_right he',ite_eq_left hf'] using hef
        rw [hf',← h₁,h₂] at hr₂
        exact (hr₂.not_gt hr₁).elim
      · exact Prod.ext (by simpa only [other,ite_eq_right he',ite_eq_right hf'] using hef)
          (((hmem e he).resolve_left (Ne.symm he')).symm.trans ((hmem f hf).resolve_left (Ne.symm hf')))
    have heq (e : ι × ι) (he : e ∈ inc i) : q e = qi (other e) := by
      by_cases h : e.1 = i
      · simp [q,event,qi,other,h]
      · have h' := (hmem e he).resolve_left (Ne.symm h)
        rw [show other e = e.1 from ite_eq_right h]
        simpa only [q,event,qi,h'] using (pProb_congr (fun ω => hsymm e.1 e.2 (ω e.1) (ω e.2)) :
          pProb p (fun ω => bad e.1 e.2 (ω e.1) (ω e.2)) = pProb p (fun ω => bad e.2 e.1 (ω e.2) (ω e.1)))
    have hsub : (inc i).image other ⊆ (univ : Finset ι).erase i := by
      intro j hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      exact mem_erase.mpr ⟨hother e he,mem_univ _⟩
    calc
      _ = ∑ e ∈ inc i, qi (other e) := sum_congr rfl heq
      _ = ∑ j ∈ (inc i).image other, qi j := (sum_image (fun _ he _ hf h => hinj he hf h)).symm
      _ ≤ ∑ j ∈ (univ : Finset ι).erase i, qi j :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pProb_nonneg hp _)
      _ ≤ _ := hinc i
  have hx (e : ι × ι) (he : e ∈ events) : 0 ≤ 2*q e ∧ 2*q e < 1 := by
    have he' : e ∈ inc e.1 := mem_filter.mpr ⟨he,by simp [S]⟩
    have h := (single_le_sum (fun j _ => hq j) he').trans (hincident e.1)
    exact ⟨mul_nonneg (by norm_num) (hq e),by linarith⟩
  have hnear (e : ι × ι) (_he : e ∈ events) :
      (∑ j ∈ events.filter (fun j => ¬Disjoint (S e) (S j)), 2*q j) ≤ 1/2 := by
    have hsub : events.filter (fun j => ¬Disjoint (S e) (S j)) ⊆ inc e.1 ∪ inc e.2 := by
      intro j hj
      obtain ⟨hj,hnd⟩ := mem_filter.mp hj
      obtain ⟨v,hv,hvj⟩ := not_disjoint_iff.mp hnd
      simp only [S,mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,hvj⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hj,hvj⟩)
    rw [← mul_sum]
    have hh := sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hq j)
    have hu : (∑ j ∈ inc e.1 ∪ inc e.2, q j) ≤ (∑ j ∈ inc e.1, q j)+(∑ j ∈ inc e.2, q j) := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg (fun j _ => hq j))
    linarith only [hh,hu,hincident e.1,hincident e.2]
  have hpositive := weighted_local_events hp events event S (fun e => 2*q e) (by
    intro e _ a b h
    have h₁ := h e.1 (by simp [S])
    have h₂ := h e.2 (by simp [S])
    simp only [event,h₁,h₂]) hx (by intro e _; unfold q; linarith) hnear
  have hsupp : ∃ ω, (∀ e ∈ events, ¬event e ω) ∧ 0 < pw p ω := by
    by_contra! h
    have hz : pProb p (fun ω => ∀ e ∈ events, ¬event e ω) = 0 := by
      unfold pProb pE
      apply sum_eq_zero
      intro ω _
      by_cases hh : ∀ e ∈ events, ¬event e ω
      · have hz : pw p ω = 0 := le_antisymm (h ω hh) (pw_nonneg hp ω)
        simp [hz]
      · simp only [ite_eq_right hh,mul_zero]
    linarith
  obtain ⟨ω,hω,hw⟩ := hsupp
  refine ⟨ω,?_,?_⟩
  · intro i
    by_contra! hi
    have hz : p i (ω i) = 0 := le_antisymm hi (hp.1 i (ω i))
    have hz' : pw p ω = 0 := prod_eq_zero (mem_univ i) hz
    linarith
  · intro i j hij
    rcases lt_or_gt_of_ne (rank.injective.ne hij) with h | h
    · exact hω (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact fun hh => hω (j,i) (mem_filter.mpr ⟨mem_univ _,h⟩) ((hsymm _ _ _ _).mp hh)

end DLP.Round11

#print axioms DLP.Round11.pair_conflict_free_choice
