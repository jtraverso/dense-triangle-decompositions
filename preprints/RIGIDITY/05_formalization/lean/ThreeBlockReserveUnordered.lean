import ThreeBlockReserveSlotEvents

namespace DLP.PaperC

open Finset
open scoped Classical

noncomputable section

variable {V : Type*}

/-- For a fixed order of a face with three distinct vertices, the
six ordered tests count a matching unordered face exactly once. -/
theorem reserve_sum_over_face_orders (a b : Fin 3 → V) (hb : Function.Injective b) (r : ℝ) :
    (∑ p : Equiv.Perm (Fin 3), if b ∘ p = a then r else 0) =
      if univ.image a = univ.image b then r else 0 := by
  by_cases h : univ.image a = univ.image b
  · have hex (i : Fin 3) : ∃ j, b j = a i := by
      have hi : a i ∈ univ.image b := h ▸ mem_image_of_mem a (mem_univ i)
      obtain ⟨j,_,hj⟩ := mem_image.mp hi
      exact ⟨j,hj⟩
    let f (i : Fin 3) := (hex i).choose
    have hf (i : Fin 3) : b (f i) = a i := (hex i).choose_spec
    have hSurj : Function.Surjective f := by
      intro j
      have hj : b j ∈ univ.image a := h.symm ▸ mem_image_of_mem b (mem_univ j)
      obtain ⟨i,_,hi⟩ := mem_image.mp hj
      exact ⟨i, hb ((hf i).trans hi)⟩
    let p := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hSurj)
    have hp : b ∘ p = a := funext hf
    have hUnique (q : Equiv.Perm (Fin 3)) (hq : b ∘ q = a) : q = p := by
      apply Equiv.ext
      intro i
      exact hb ((congrFun hq i).trans (congrFun hp i).symm)
    rw [ite_eq_left h, sum_eq_single p]
    · simp [hp]
    · intro q _ hq
      exact ite_eq_right (fun e => hq (hUnique q e))
    · simp
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro p _
    apply ite_eq_right
    intro hp
    apply h
    rw [← hp]
    ext v
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨p i,hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := p.surjective i
      exact ⟨j,hi⟩

def reserveUnorderedTerm (missing : (Fin 3 → V) → Fin 3 → Bool)
    (face : Finset V) (j : ReserveReplacementTerm) (t : Fin 3 → V) (path : List V) : ℝ :=
  if path.length = 12 ∧ univ.image (reservePathSlots t path ∘ reserveReplacementSlots j) = face
  then (reserveReplacementSign (missing t) j : ℝ) else 0

theorem reserve_unordered_term_eq_orders (missing : (Fin 3 → V) → Fin 3 → Bool)
    (out : Fin 3 → V) (hOut : Function.Injective out)
    (j : ReserveReplacementTerm) (t : Fin 3 → V) (path : List V) :
    reserveUnorderedTerm missing (univ.image out) j t path =
      ∑ p : Equiv.Perm (Fin 3), reserveOrderedTerm missing (out ∘ p) j t path := by
  by_cases h : path.length = 12
  · simp only [reserveUnorderedTerm, h, true_and, reserve_ordered_term_eq missing t _ j path h]
    exact (reserve_sum_over_face_orders _ out hOut _).symm
  · simp [reserveUnorderedTerm, reserveOrderedTerm, h]

/-- The actual unordered signed matrix has the same uniform bound,
with each matched face counted once. -/
theorem reserve_unordered_matrix_column_bound [Fintype V]
    (full : Finset (Fin 3 → V)) (pool : (Fin 3 → V) → List V → Finset V)
    (missing : (Fin 3 → V) → Fin 3 → Bool) (out : Fin 3 → V) (hOut : Function.Injective out)
    {c : ℝ} {m : ℕ} (hn : 0 < Fintype.card V) (hm : 0 < m) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hScale : c * Fintype.card V ≤ (m : ℝ))
    (hPool : ∀ t ∈ full, ∀ h, m ≤ (pool t h).card) :
    (∑ t ∈ full, |∑ j : ReserveReplacementTerm, reservePathMean (reserve_uniform_draw (pool t)) 12
        (reserveUnorderedTerm missing (univ.image out) j t)|) ≤ 150 * (1 / c)^3 := by
  have hMean (t : Fin 3 → V) (j : ReserveReplacementTerm) :
      reservePathMean (reserve_uniform_draw (pool t)) 12
        (reserveUnorderedTerm missing (univ.image out) j t) =
      ∑ p : Equiv.Perm (Fin 3), reservePathMean (reserve_uniform_draw (pool t)) 12
        (reserveOrderedTerm missing (out ∘ p) j t) := by
    simp_rw [reservePathMean, reserve_unordered_term_eq_orders missing out hOut j t, mul_sum]
    exact sum_comm
  simp_rw [hMean]
  have hsum (t : Fin 3 → V) := sum_comm (s := (univ : Finset ReserveReplacementTerm))
    (t := (univ : Finset (Equiv.Perm (Fin 3))))
    (f := fun j p => reservePathMean (reserve_uniform_draw (pool t)) 12
      (reserveOrderedTerm missing (out ∘ p) j t))
  simpa only [hsum] using reserve_permuted_matrix_column_bound
    full pool missing out hn hm hc hc₁ hScale hPool

/-- The column estimate can be stated directly for a face in the
physical host, independently of an ordering of its vertices. -/
theorem reserve_face_matrix_column_bound [Fintype V]
    (full : Finset (Fin 3 → V)) (pool : (Fin 3 → V) → List V → Finset V)
    (missing : (Fin 3 → V) → Fin 3 → Bool) (face : Finset V) (hFace : face.card = 3)
    {c : ℝ} {m : ℕ} (hn : 0 < Fintype.card V) (hm : 0 < m) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hScale : c * Fintype.card V ≤ (m : ℝ))
    (hPool : ∀ t ∈ full, ∀ h, m ≤ (pool t h).card) :
    (∑ t ∈ full, |∑ j : ReserveReplacementTerm, reservePathMean (reserve_uniform_draw (pool t)) 12
        (reserveUnorderedTerm missing face j t)|) ≤ 150 * (1 / c)^3 := by
  let e : Fin 3 ≃ ↥face := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hFace)).symm
  let out (i : Fin 3) : V := (e i).val
  have hOut : Function.Injective out := fun _ _ h => e.injective (Subtype.ext h)
  have hImage : univ.image out = face := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (e i).property
    · intro ha
      obtain ⟨i,hi⟩ := e.surjective ⟨a,ha⟩
      exact mem_image.mpr ⟨i,mem_univ i,congrArg Subtype.val hi⟩
  exact hImage ▸ reserve_unordered_matrix_column_bound full pool missing out hOut
    hn hm hc hc₁ hScale hPool

/-- Exact boundary of the physical row, with one coefficient per
unordered face. Validity of a draw path supplies the permitted faces
and the incidence value of each active term. -/
theorem reserve_unordered_table_path_boundary (w : V → V → ℝ)
    (hSymm : ∀ u v, w u v = w v u)
    (surviving : Finset (Finset V)) (inc : Finset V → ℝ)
    (missing : (Fin 3 → V) → Fin 3 → Bool) (t : Fin 3 → V)
    (path : List V) (hLength : path.length = 12)
    (hSurvive : ∀ j, reserveReplacementSign (missing t) j ≠ 0 →
      univ.image (reservePathSlots t path ∘ reserveReplacementSlots j) ∈ surviving ∧
      inc (univ.image (reservePathSlots t path ∘ reserveReplacementSlots j)) =
        triangleCharge w (reservePathSlots t path (reserveReplacementSlots j 0))
          (reservePathSlots t path (reserveReplacementSlots j 1))
          (reservePathSlots t path (reserveReplacementSlots j 2))) :
    (∑ face ∈ surviving, (∑ j : ReserveReplacementTerm, reserveUnorderedTerm missing face j t path) *
      inc face) =
      triangleCharge w (reservePathSlots t path 0) (reservePathSlots t path 1)
        (reservePathSlots t path 2) -
      ∑ i : Fin 3, if missing t i then
        triangleCharge w (reservePathSlots t path (reserveWedgeSlots i 0))
          (reservePathSlots t path (reserveWedgeSlots i 1))
          (reservePathSlots t path (reserveRepairSlots i 0)) else 0 := by
  let face (j : ReserveReplacementTerm) := univ.image (reservePathSlots t path ∘ reserveReplacementSlots j)
  let sign (j : ReserveReplacementTerm) : ℝ := reserveReplacementSign (missing t) j
  let charge (j : ReserveReplacementTerm) := triangleCharge w
    (reservePathSlots t path (reserveReplacementSlots j 0))
    (reservePathSlots t path (reserveReplacementSlots j 1))
    (reservePathSlots t path (reserveReplacementSlots j 2))
  have hTerm (f : Finset V) (j : ReserveReplacementTerm) :
      reserveUnorderedTerm missing f j t path = if face j = f then sign j else 0 := by
    simp [reserveUnorderedTerm, hLength, face, sign]
  calc
    _ = ∑ j : ReserveReplacementTerm, ∑ f ∈ surviving, reserveUnorderedTerm missing f j t path * inc f := by
      simp_rw [sum_mul]
      exact sum_comm
    _ = ∑ j : ReserveReplacementTerm, sign j * charge j := by
      apply sum_congr rfl
      intro j _
      simp_rw [hTerm, ite_mul, zero_mul]
      rw [sum_ite_eq]
      by_cases h : reserveReplacementSign (missing t) j = 0
      · simp [sign, h]
      · obtain ⟨hf,hi⟩ := hSurvive j h
        change face j ∈ surviving at hf
        change inc (face j) = charge j at hi
        rw [ite_eq_left hf, hi]
    _ = _ := reserve_replacement_table_boundary w hSymm (reservePathSlots t path) (missing t)

#print axioms reserve_sum_over_face_orders
#print axioms reserve_unordered_term_eq_orders
#print axioms reserve_unordered_matrix_column_bound
#print axioms reserve_face_matrix_column_bound
#print axioms reserve_unordered_table_path_boundary

end

end DLP.PaperC
