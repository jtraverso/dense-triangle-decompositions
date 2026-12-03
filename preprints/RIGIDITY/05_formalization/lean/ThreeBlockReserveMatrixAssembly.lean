import ThreeBlockReservePhysicalSchedule
import ThreeBlockReserveExpectedRow
import ThreeBlockReserveUnordered

namespace DLP.PaperC

open Finset TypedTriangle
open scoped Classical

noncomputable section

variable {V I : Type} [Fintype V]

def reserveRealFaceInc (T : Finset V) (e : Sym2 V) : ℝ :=
  if e ∈ triEdges T then 1 else 0

def reserveCanonicalMean (H : Host V I) (F : Set (Multiset I)) (i e : Sym2 V) : ℝ :=
  let C := reserveCanonicalPool H F i
  ∑ a ∈ C, (1 / (C.card : ℝ)) * reserveRealFaceInc (insert a i.toFinset) e

def reserveAveragedRow (H : Host V I) (t : Fin 3 → V)
    (pool : List V → Finset V) (s : Finset V) : ℝ :=
  ∑ j : ReserveReplacementTerm, reservePathMean (reserve_uniform_draw pool) 12
    (reserveUnorderedTerm (reserveMissingMask H) s j t)

private def edgeUnit (e : Sym2 V) (a b : V) : ℝ :=
  if e = s(a,b) then 1 else 0

omit [Fintype V] in
private theorem edgeUnit_symm (e : Sym2 V) (a b : V) : edgeUnit e a b = edgeUnit e b a := by
  simp only [edgeUnit, Sym2.eq_swap]

omit [Fintype V] in
private theorem real_inc_eq_charge {u v z : V} (h₁ : u ≠ v) (h₂ : u ≠ z) (h₃ : v ≠ z)
    (e : Sym2 V) : reserveRealFaceInc {u,v,z} e = triangleCharge (edgeUnit e) u v z := by
  rw [reserveRealFaceInc, triEdges_eq_insert_wedge h₁ h₂ h₃]
  have he₁ : s(u,v) ≠ s(u,z) := by simp [h₂,h₃]
  have he₂ : s(u,v) ≠ s(v,z) := by simp [h₁,h₂,h₃]
  have he₃ : s(u,z) ≠ s(v,z) := by simp [h₁,h₂]
  by_cases ha : e = s(u,v) <;> by_cases hb : e = s(u,z) <;> by_cases hc : e = s(v,z) <;>
    simp_all [edgeUnit, triangleCharge, wedge]

private theorem pair_inc_sum (t : Fin 3 → V) (hCard : (univ.image t).card = 3) (e : Sym2 V) :
    (∑ i : Fin 3, edgeUnit e (t (reserveWedgeRoots i 0)) (t (reserveWedgeRoots i 1))) =
      reserveRealFaceInc (univ.image t) e := by
  rw [reserve_image_three] at hCard ⊢
  obtain ⟨h₁,h₂,h₃⟩ := distinct_of_card_three hCard
  rw [real_inc_eq_charge h₁ h₂ h₃]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [reserveWedgeRoots, triangleCharge, edgeUnit, add_assoc]

private theorem canonical_vertex_adj {H : Host V I} {F : Set (Multiset I)} {u v a : V}
    (h : a ∈ reserveCanonicalPool H F s(u,v)) :
    H.G.Adj u a ∧ H.G.Adj v a := by
  obtain ⟨x,y,he,hxa,hya,_⟩ := (mem_filter.mp h).2
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hxa,hya⟩
  · exact ⟨hya,hxa⟩

private theorem canonical_vertex_inc {H : Host V I} {F : Set (Multiset I)} {u v a : V}
    (huv : u ≠ v) (h : a ∈ reserveCanonicalPool H F s(u,v)) (e : Sym2 V) :
    reserveRealFaceInc (insert a (s(u,v) : Sym2 V).toFinset) e =
      triangleCharge (edgeUnit e) u v a := by
  obtain ⟨hua,hva⟩ := canonical_vertex_adj h
  rw [Sym2.toFinset_mk_eq]
  have ht : (insert a ({u,v} : Finset V)) = {u,v,a} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  rw [ht]
  exact real_inc_eq_charge huv hua.ne hva.ne e

private theorem matrix_wedge_left :
    ∀ i, reserveWedgeSlots i 0 =
      finSumFinEquiv (.inl (reserveWedgeRoots i 0) : Fin 3 ⊕ Fin 12) := by decide
private theorem matrix_wedge_right :
    ∀ i, reserveWedgeSlots i 1 =
      finSumFinEquiv (.inl (reserveWedgeRoots i 1) : Fin 3 ⊕ Fin 12) := by decide
private theorem matrix_canonical :
    ∀ i, reserveRepairSlots i 0 =
      finSumFinEquiv (.inr (reserveCanonicalPosition i) : Fin 3 ⊕ Fin 12) := by decide

private theorem assembly_path_length {k : ℕ} {p : List V} (h : p ∈ reserve_draw_paths k) :
    p.length = k := by
  induction k generalizing p with
  | zero => simpa [reserve_draw_paths] using h
  | succ k ih =>
    obtain ⟨⟨a,rest⟩, hp, rfl⟩ := mem_image.mp (by simpa only [reserve_draw_paths] using h)
    rw [List.length_cons, ih (mem_product.mp hp).2]

/-- A physical row has the full incidence minus the shared mean
canonical columns, one for each missing root pair. -/
theorem reserve_physical_row_boundary (H : Host V I) (F : Set (Multiset I))
    (t : Fin 3 → V) (hCard : (univ.image t).card = 3)
    (pool : List V → Finset V) (hPool : ∀ h, 0 < (pool h).card)
    (hCanon : ∀ i h, h.length = (reserveCanonicalPosition i).val →
      pool h = reserveCanonicalPool H F (reserveRowPair t i))
    (hLive : ∀ p ∈ reserve_draw_paths 12, reserve_joint_weight (reserve_uniform_draw pool) [] p ≠ 0 →
      ∀ j, reserveReplacementSign (reserveMissingMask H t) j ≠ 0 →
        IsAllowed H F (univ.image (reservePathSlots t p ∘ reserveReplacementSlots j)))
    (e : Sym2 V) :
    (∑ s ∈ allowed H F, reserveAveragedRow H t pool s * reserveRealFaceInc s e) =
      reserveRealFaceInc (univ.image t) e -
        ∑ i : Fin 3, if reserveMissingMask H t i then
          reserveCanonicalMean H F (reserveRowPair t i) e else 0 := by
  let W (i : Fin 3) (a : Option V) :=
    triangleCharge (edgeUnit e) (t (reserveWedgeRoots i 0)) (t (reserveWedgeRoots i 1)) (a.getD (t 0))
  have hroot (p : List V) (i : Fin 3) :
      reservePathSlots t p (finSumFinEquiv (.inl i : Fin 3 ⊕ Fin 12)) = t i := by
    simp [reservePathSlots,reserveSlotRead]
  have hVirtual (p : List V) (i : Fin 3) :
      triangleCharge (edgeUnit e) (reservePathSlots t p (reserveWedgeSlots i 0))
        (reservePathSlots t p (reserveWedgeSlots i 1))
        (reservePathSlots t p (reserveRepairSlots i 0)) =
      W i p[(reserveCanonicalPosition i).val]? := by
    rw [matrix_wedge_left,matrix_wedge_right,hroot,hroot,matrix_canonical]
    simp [W,reservePathSlots,reserveSlotRead]
  rw [reserve_image_three] at hCard
  obtain ⟨h₁,h₂,h₃⟩ := distinct_of_card_three hCard
  have hStart :
      reserveRealFaceInc (univ.image t) e = triangleCharge (edgeUnit e) (t 0) (t 1) (t 2) := by
    rw [reserve_image_three]
    exact real_inc_eq_charge h₁ h₂ h₃ e
  have hMean (i : Fin 3) :
      (∑ a ∈ reserveCanonicalPool H F (reserveRowPair t i),
        (1 / ((reserveCanonicalPool H F (reserveRowPair t i)).card : ℝ)) * W i (some a)) =
        reserveCanonicalMean H F (reserveRowPair t i) e := by
    unfold reserveCanonicalMean
    apply sum_congr rfl
    intro a ha
    have hpair : t (reserveWedgeRoots i 0) ≠ t (reserveWedgeRoots i 1) := by
      fin_cases i <;> first | exact h₁ | exact h₂ | exact h₃
    exact congrArg (_ * ·) (canonical_vertex_inc hpair ha e).symm
  unfold reserveAveragedRow
  rw [reserve_average_scheduled_row (allowed H F) (fun s => reserveRealFaceInc s e)
    (fun s j p => reserveUnorderedTerm (reserveMissingMask H) s j t p) pool
    (fun i => reserveCanonicalPool H F (reserveRowPair t i)) (reserveMissingMask H t)
    (triangleCharge (edgeUnit e) (t 0) (t 1) (t 2)) W hPool (fun i _ => hCanon i) ?_]
  · simp only [hStart, hMean]
  · intro p hp hpMass
    have hroot₀ : reservePathSlots t p 0 = t 0 := hroot p 0
    have hroot₁ : reservePathSlots t p 1 = t 1 := hroot p 1
    have hroot₂ : reservePathSlots t p 2 = t 2 := hroot p 2
    rw [reserve_unordered_table_path_boundary (edgeUnit e) (edgeUnit_symm e)
      (allowed H F) (fun s => reserveRealFaceInc s e) (reserveMissingMask H) t p
      (assembly_path_length hp) ?_]
    · simp only [hroot₀,hroot₁,hroot₂,hVirtual]
    · intro j hj
      have ha := hLive p hp hpMass j hj
      refine ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,?_⟩
      rw [reserve_image_three] at ha ⊢
      obtain ⟨ha₁,ha₂,ha₃⟩ := distinct_of_card_three ha.1
      exact real_inc_eq_charge ha₁ ha₂ ha₃ e

/-- The finite list of missing wedges is the missing-edge sum for the
full-template triangle. This form is what cancels under the exact load. -/
theorem reserve_missing_pair_sum {G H : Host V I} {F : Set (Multiset I)}
    {t : Fin 3 → V} (hT : IsAllowed G F (univ.image t)) (q : Sym2 V → ℝ) :
    (∑ i : Fin 3, if reserveMissingMask H t i then q (reserveRowPair t i) else 0) =
      ∑ e ∈ edges G \ edges H, reserveRealFaceInc (univ.image t) e * q e := by
  have hCard := hT.1
  rw [reserve_image_three] at hT
  obtain ⟨h₁,h₂,h₃,_⟩ := reserve_allowed_data hT
  let M := edges G \ edges H
  have hpair (i : Fin 3) :
      reserveMissingMask H t i = true ↔ reserveRowPair t i ∈ M := by
    have hG : G.G.Adj (t (reserveWedgeRoots i 0)) (t (reserveWedgeRoots i 1)) := by
      fin_cases i <;> first | exact h₁ | exact h₂ | exact h₃
    simp [reserveMissingMask,reserveRowPair, M, edges, hG]
  calc
    _ = ∑ i : Fin 3, ∑ e ∈ M, edgeUnit e (t (reserveWedgeRoots i 0)) (t (reserveWedgeRoots i 1)) * q e := by
      apply sum_congr rfl
      intro i _
      simp only [edgeUnit, ite_mul, one_mul, zero_mul, sum_ite_eq', hpair]
      rfl
    _ = ∑ e ∈ M, reserveRealFaceInc (univ.image t) e * q e := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_mul, pair_inc_sum t hCard e]

/-- Construct the bounded real replacement matrix on the physical
reserve, from clone supply alone. Its virtual column is shared by
all input faces containing a given missing edge. -/
theorem reserve_physical_replacement_matrix {G H : Host V I} {F : Set (Multiset I)}
    {m : ℕ} {c : ℝ} (hLab : G.lab = H.lab)
    (hSupply : ReserveCloneSupply H F m) (hm : 0 < m) (hn : 0 < Fintype.card V)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hScale : c * Fintype.card V ≤ (m : ℝ))
    (full : Finset (Fin 3 → V)) (hFull : ∀ t ∈ full, IsAllowed G F (univ.image t)) :
    ∃ matrix : (Fin 3 → V) → Finset V → ℝ,
      (∀ s, ∑ t ∈ full, |matrix t s| ≤ 150 * (1 / c)^3) ∧
      (∀ t ∈ full, ∀ e,
        (∑ s ∈ (allowed H F).filter (fun s => e ∈ triEdges s), matrix t s) =
          reserveRealFaceInc (univ.image t) e -
            ∑ i ∈ edges G \ edges H, reserveRealFaceInc (univ.image t) i * reserveCanonicalMean H F i e) := by
  have hType (t : Fin 3 → V) (ht : t ∈ full) :
      ({H.lab (t 0),H.lab (t 1),H.lab (t 2)} : Multiset I) ∈ F := by
    have h := hFull t ht
    rw [reserve_image_three] at h
    simpa only [hLab] using (reserve_allowed_data h).2.2.2
  let pool (t : Fin 3 → V) :=
    if ht : t ∈ full then (reserve_physical_row_schedule H F hSupply t (hType t ht)).choose else fun _ => univ
  have hRow (t : Fin 3 → V) (ht : t ∈ full) :=
    (reserve_physical_row_schedule H F hSupply t (hType t ht)).choose_spec
  let matrix (t : Fin 3 → V) (s : Finset V) :=
    if IsAllowed H F s then reserveAveragedRow H t (pool t) s else 0
  refine ⟨matrix, ?_, ?_⟩
  · intro s
    by_cases hs : IsAllowed H F s
    · simp only [matrix, ite_eq_left hs, reserveAveragedRow]
      apply reserve_face_matrix_column_bound full pool (reserveMissingMask H) s hs.1 hn hm hc hc₁ hScale
      intro t ht
      simpa only [pool,dite_eq_left ht] using (hRow t ht).1
    · simp only [matrix, ite_eq_right hs, abs_zero, sum_const_zero]
      positivity
  · intro t ht e
    have h := hRow t ht
    have hBound := reserve_physical_row_boundary H F t (hFull t ht).1
      (reserve_physical_row_schedule H F hSupply t (hType t ht)).choose
      (fun p => hm.trans_le (h.1 p)) h.2.1 h.2.2 e
    rw [reserve_missing_pair_sum (H := H) (hFull t ht) (fun i => reserveCanonicalMean H F i e)] at hBound
    rw [← hBound, sum_filter]
    apply sum_congr rfl
    intro s hs
    have ha : IsAllowed H F s := (mem_filter.mp hs).2
    by_cases he : e ∈ triEdges s
    · simp [matrix,pool,ht,ha,reserveRealFaceInc,he]
    · simp [matrix,reserveRealFaceInc,he]

#print axioms reserve_physical_row_boundary
#print axioms reserve_missing_pair_sum
#print axioms reserve_physical_replacement_matrix

end

end DLP.PaperC
