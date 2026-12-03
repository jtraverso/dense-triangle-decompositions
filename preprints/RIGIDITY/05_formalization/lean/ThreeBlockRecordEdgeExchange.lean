import ThreeBlockRecordValidRows
import Mathlib.Data.Sym.Sym2
import Mathlib.Logic.Equiv.Basic

namespace DLP.PaperC

open Finset
open scoped Classical

variable {V C L : Type*} [Fintype V]

noncomputable def recordNeighbors (cell : V → C) (adj : C → C → Bool) (a : V) : Finset V :=
  univ.filter fun b => adj (cell a) (cell b)

noncomputable def recordCell (cell : V → C) (c : C) : Finset V :=
  univ.filter fun a => cell a = c

structure RecordEdgeLabeling (cell : V → C) (adj : C → C → Bool)
    (through : C → C → L → Bool) where
  label : V → V → L
  degrees : V → L → ℤ
  symmetric : ∀ a b, label a b = label b a
  valid : ∀ a, RecordValidRow (through (cell a)) (recordNeighbors cell adj a) cell (label a) (degrees a)

noncomputable def recordBlocked (diagram : Finset (Sym2 V)) (u v : V) : Finset V :=
  univ.filter fun w => s(u,w) ∈ diagram ∨ s(v,w) ∈ diagram

omit [Fintype V] in
private theorem cell_swap (cell : V → C) {u v : V} (huv : cell u = cell v) (a : V) :
    cell (Equiv.swap u v a) = cell a := by
  by_cases ha : a = u
  · subst a
    simp [huv]
  by_cases hb : a = v
  · subst a
    simp [huv]
  · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- A frozen edge incident to one of two roots blocks at most one
possible exchange neighbor. -/
theorem record_blocked_card (cell : V → C) (adj : C → C → Bool)
    (hNoLoop : ∀ c, adj c c = false) {u v : V} (huv : cell u = cell v)
    (diagram : Finset (Sym2 V)) :
    (recordNeighbors cell adj u ∩ recordBlocked diagram u v).card ≤ diagram.card := by
  let blocked := recordNeighbors cell adj u ∩ recordBlocked diagram u v
  let edge (w : V) : Sym2 V := if s(u,w) ∈ diagram then s(u,w) else s(v,w)
  refine card_le_card_of_injOn edge ?_ ?_
  · intro w hw
    have h := (mem_filter.mp (mem_inter.mp hw).2).2
    dsimp [edge]
    split_ifs with hm
    · exact hm
    · exact h.resolve_left hm
  · intro w hw z hz he
    have hne (a : V) (ha : a ∈ blocked) : a ≠ u ∧ a ≠ v := by
      have h := (mem_filter.mp (mem_inter.mp ha).1).2
      constructor
      · intro eq
        subst a
        simp [hNoLoop] at h
      · intro eq
        subst a
        simp [← huv,hNoLoop] at h
    have hw' := hne w hw
    have hz' := hne z hz
    dsimp [edge] at he
    split_ifs at he <;> rcases Sym2.eq_iff.mp he with h | h
    all_goals first | exact h.2 | exact (hw'.1 h.2).elim | exact (hw'.2 h.2).elim

/-- Perform all selected exchanges by updating both orientations of
every affected edge. -/
noncomputable def recordExchange (u v : V) (selected : Finset V) (label : V → V → L)
    (a b : V) : L :=
  label (if b ∈ selected then Equiv.swap u v a else a)
    (if a ∈ selected then Equiv.swap u v b else b)

omit [Fintype V] in
private theorem record_exchange_root {u v : V} {selected : Finset V}
    (hu : u ∉ selected) (hv : v ∉ selected) (label : V → V → L) :
    recordExchange u v selected label u = recordSwapLabel selected (label u) (label v) ∧
    recordExchange u v selected label v = recordSwapLabel selected (label v) (label u) := by
  constructor <;> funext a <;> by_cases ha : a ∈ selected <;>
    simp [recordExchange, recordSwapLabel, hu, hv, ha]

private theorem record_exchange_row (cell : V → C) (adj : C → C → Bool)
    {u v a : V} (huv : cell u = cell v) (hau : a ≠ u) (hav : a ≠ v)
    (selected : Finset V) (label : V → V → L) (p : C × L) :
    (∑ b ∈ recordNeighbors cell adj a, recordLabelScore p (cell b)
      (recordExchange u v selected label a b)) =
    ∑ b ∈ recordNeighbors cell adj a, recordLabelScore p (cell b) (label a b) := by
  by_cases ha : a ∈ selected
  · refine sum_bij (fun b _ => Equiv.swap u v b) ?_ ?_ ?_ ?_
    · intro b hb
      have hn := (mem_filter.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [cell_swap cell huv] using hn⟩
    · intro b _ b' _ h
      exact (Equiv.swap u v).injective h
    · intro b hb
      refine ⟨Equiv.swap u v b, ?_, Equiv.swap_apply_self _ _ _⟩
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [cell_swap cell huv] using (mem_filter.mp hb).2⟩
    · intro b _
      simp [recordExchange, ha, Equiv.swap_apply_of_ne_of_ne hau hav, cell_swap cell huv]
  · apply sum_congr rfl
    intro b _
    simp [recordExchange, ha, Equiv.swap_apply_of_ne_of_ne hau hav]

private theorem record_exchange_frozen
    (diagram : Finset (Sym2 V)) {u v : V} {selected : Finset V}
    (h : ∀ w ∈ selected, w ∉ recordBlocked diagram u v)
    (label : V → V → L) {a b : V} (hab : s(a,b) ∈ diagram) :
    recordExchange u v selected label a b = label a b := by
  have hf {w : V} (hw : w ∈ selected) : s(u,w) ∉ diagram ∧ s(v,w) ∉ diagram := by
    simpa [recordBlocked] using h w hw
  have hLeft (hb : b ∈ selected) : Equiv.swap u v a = a := by
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl
      exact (hf hb).1 hab
    · rintro rfl
      exact (hf hb).2 hab
  have hRight (ha : a ∈ selected) : Equiv.swap u v b = b := by
    have hba : s(b,a) ∈ diagram := by rwa [Sym2.eq_swap]
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl
      exact (hf ha).1 hba
    · rintro rfl
      exact (hf ha).2 hba
  by_cases ha : a ∈ selected <;> by_cases hb : b ∈ selected <;>
    simp [recordExchange, ha, hb, hLeft, hRight]

private noncomputable def recordUpdatePair {A : Type*} (f : V → A) (u v : V)
    (x y : A) (a : V) : A :=
  if a = u then x else if a = v then y else f a

omit [Fintype V] in
private theorem record_sum_pair_difference (S : Finset V) (f g : V → ℤ)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
    (hSame : ∀ a ∈ S, a ≠ u → a ≠ v → g a = f a) :
    (∑ a ∈ S, g a) - (∑ a ∈ S, f a) =
      (g u + g v) - (f u + f v) := by
  have hv' : v ∈ S.erase u := mem_erase.mpr ⟨hne.symm,hv⟩
  have hRest : ∑ a ∈ (S.erase u).erase v, g a = ∑ a ∈ (S.erase u).erase v, f a := by
    apply sum_congr rfl
    intro a ha
    obtain ⟨hav,ha⟩ := mem_erase.mp ha
    obtain ⟨hau,h⟩ := mem_erase.mp ha
    exact hSame a h hau hav
  calc
    _ = ((∑ a ∈ (S.erase u).erase v, g a) + g v + g u) -
        ((∑ a ∈ (S.erase u).erase v, f a) + f v + f u) := by
          rw [sum_erase_add _ _ hv',sum_erase_add _ _ hu,
            sum_erase_add _ _ hv',sum_erase_add _ _ hu]
    _ = _ := by rw [hRest]; ring

noncomputable def recordEnergy {cell : V → C} {adj : C → C → Bool}
    {through : C → C → L → Bool} [Fintype L] (A : RecordEdgeLabeling cell adj through) : ℤ :=
  ∑ a : V, ∑ j : L, (A.degrees a j)^2

private theorem record_global_move [Fintype C] [Fintype L]
    (cell : V → C) (adj : C → C → Bool) (hNoLoop : ∀ c, adj c c = false)
    (through : C → C → L → Bool)
    (A : RecordEdgeLabeling cell adj through)
    (diagram : Finset (Sym2 V)) {u v : V} (huv : cell u = cell v) (huv' : u ≠ v)
    (s : Finset V) (x y : L → ℤ)
    (hs : s ⊆ recordNeighbors cell adj u \ recordBlocked diagram u v)
    (hx : RecordValidRow (through (cell u)) (recordNeighbors cell adj u) cell
      (recordSwapLabel s (A.label u) (A.label v)) x)
    (hy : RecordValidRow (through (cell u)) (recordNeighbors cell adj u) cell
      (recordSwapLabel s (A.label v) (A.label u)) y)
    (hTotal : x + y = A.degrees u + A.degrees v)
    (hDecrease : (∑ j : L, ((x j)^2 + (y j)^2)) <
      ∑ j : L, ((A.degrees u j)^2 + (A.degrees v j)^2)) :
    ∃ A' : RecordEdgeLabeling cell adj through,
      (∀ a b, s(a,b) ∈ diagram → A'.label a b = A.label a b) ∧
      (∀ c j, (∑ a ∈ recordCell cell c, A'.degrees a j) =
        ∑ a ∈ recordCell cell c, A.degrees a j) ∧
      recordEnergy A' < recordEnergy A := by
  let n := recordNeighbors cell adj u
  have hNv : recordNeighbors cell adj v = n := by simp [n, recordNeighbors, huv]
  have hu : u ∉ s := by
    intro h
    have hn := (mem_filter.mp (mem_sdiff.mp (hs h)).1).2
    simp [hNoLoop] at hn
  have hv : v ∉ s := by
    intro h
    have hn := (mem_filter.mp (mem_sdiff.mp (hs h)).1).2
    simp [← huv,hNoLoop] at hn
  let label' := recordExchange u v s A.label
  let degrees' := recordUpdatePair A.degrees u v x y
  have hU : degrees' u = x := by simp [degrees',recordUpdatePair]
  have hV : degrees' v = y := by simp [degrees',recordUpdatePair,huv'.symm]
  have hOther {a : V} (hau : a ≠ u) (hav : a ≠ v) : degrees' a = A.degrees a := by
    simp [degrees',recordUpdatePair,hau,hav]
  have hLabelSym (a b : V) : label' a b = label' b a := A.symmetric _ _
  obtain ⟨hlU,hlV⟩ := record_exchange_root hu hv A.label
  have hRows (a : V) :
      RecordValidRow (through (cell a)) (recordNeighbors cell adj a) cell (label' a) (degrees' a) := by
    by_cases hau : a = u
    · subst a
      simpa only [hU, label', hlU] using hx
    by_cases hav : a = v
    · subst a
      simpa only [hV, label', hlV, hNv, ← huv, n] using hy
    · intro p
      rw [hOther hau hav]
      change recordDegreeDuplicate (through (cell a)) (A.degrees a) p =
        ∑ b ∈ recordNeighbors cell adj a, recordLabelScore p (cell b)
          (recordExchange u v s A.label a b)
      rw [record_exchange_row cell adj huv hau hav, A.valid a p]
  let A' : RecordEdgeLabeling cell adj through := ⟨label',degrees',hLabelSym,hRows⟩
  refine ⟨A',?_,?_,?_⟩
  · intro a b h
    exact record_exchange_frozen diagram (fun w hw => (mem_sdiff.mp (hs hw)).2) A.label h
  · intro c j
    change (∑ a ∈ recordCell cell c, degrees' a j) = _
    by_cases hc : cell u = c
    · have huc : u ∈ recordCell cell c := mem_filter.mpr ⟨mem_univ _,hc⟩
      have hvc : v ∈ recordCell cell c := mem_filter.mpr ⟨mem_univ _,huv.symm.trans hc⟩
      have h := record_sum_pair_difference (recordCell cell c)
        (fun a => A.degrees a j) (fun a => degrees' a j) huc hvc huv'
        (fun a _ hau hav => congrFun (hOther hau hav) j)
      have ht := congrFun hTotal j
      simp only [Pi.add_apply] at ht
      rw [hU,hV,ht,sub_self] at h
      exact sub_eq_zero.mp h
    · apply sum_congr rfl
      intro a ha
      have ha' := (mem_filter.mp ha).2
      exact congrFun
        (hOther (fun h => hc (h ▸ ha')) (fun h => hc (huv.trans (h ▸ ha')))) j
  · have h := record_sum_pair_difference (univ : Finset V)
        (fun a => ∑ j : L, (A.degrees a j)^2) (fun a => ∑ j : L, (degrees' a j)^2)
        (mem_univ u) (mem_univ v) huv' (fun a _ hau hav => by rw [hOther hau hav])
    rw [hU,hV] at h
    simp only [sum_add_distrib] at hDecrease
    change (∑ a : V, ∑ j : L, (degrees' a j)^2) < _
    exact sub_neg.mp (h.trans_lt (sub_neg.mpr hDecrease))

universe uv

/-- The bound on record widths is fixed before the host and the diagram.
For the diagram of tiny triangles, its number of edges is at most
three times the number of triangles. -/
theorem record_balance_edge_labeling {C L : Type*} [Fintype C] [Fintype L]
    (through : C → C → L → Bool) :
    ∃ B : ℕ, ∀ {V : Type uv} [Fintype V] (cell : V → C) (adj : C → C → Bool)
      (hNoLoop : ∀ c, adj c c = false) (diagram : Finset (Sym2 V))
      (A : RecordEdgeLabeling cell adj through),
      ∃ A' : RecordEdgeLabeling cell adj through,
        (∀ a b, s(a,b) ∈ diagram → A'.label a b = A.label a b) ∧
        (∀ c j, (∑ a ∈ recordCell cell c, A'.degrees a j) =
          ∑ a ∈ recordCell cell c, A.degrees a j) ∧
        (∀ a j, |(A'.degrees a j : ℝ) -
          (∑ b ∈ recordCell cell (cell a), (A.degrees b j : ℝ)) /
            ((recordCell cell (cell a)).card : ℝ)| ≤ ((diagram.card + 1) * B : ℕ)) := by
  choose bound hBound using fun c => record_balance_valid_rows.{uv} (through c)
  let B := ∑ c : C, bound c
  refine ⟨B,?_⟩
  intro V _ cell adj hNoLoop diagram A
  let admissible (P : RecordEdgeLabeling cell adj through) :=
    (∀ a b, s(a,b) ∈ diagram → P.label a b = A.label a b) ∧
    (∀ c j, (∑ a ∈ recordCell cell c, P.degrees a j) =
      ∑ a ∈ recordCell cell c, A.degrees a j)
  have hNonneg (P : RecordEdgeLabeling cell adj through) : 0 ≤ recordEnergy P :=
    sum_nonneg (fun a _ => sum_nonneg (fun j _ => sq_nonneg (P.degrees a j)))
  have hExists : ∃ n : ℕ, ∃ P, admissible P ∧ (recordEnergy P).toNat = n :=
    ⟨(recordEnergy A).toNat,A,⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,rfl⟩
  obtain ⟨P,hP,hMin⟩ := Nat.find_spec hExists
  refine ⟨P,hP.1,hP.2,?_⟩
  intro u j
  have hu : u ∈ recordCell cell (cell u) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hMean :
      (∑ b ∈ recordCell cell (cell u), (P.degrees b j : ℝ)) =
        ∑ b ∈ recordCell cell (cell u), (A.degrees b j : ℝ) := by
    exact_mod_cast hP.2 (cell u) j
  rw [← hMean]
  apply record_width_from_pairwise _ _ u ((diagram.card + 1) * B) hu
  intro v hv
  have huv : cell u = cell v := (mem_filter.mp hv).2.symm
  by_contra! hLarge
  have hne : u ≠ v := by
    rintro rfl
    simp at hLarge
  let n := recordNeighbors cell adj u
  let frozen := recordBlocked diagram u v
  have hNv : recordNeighbors cell adj v = n := by simp [n,recordNeighbors,huv]
  have hRow : RecordValidRow (through (cell u)) n cell (P.label v) (P.degrees v) := by
    simpa only [n, huv, ← hNv] using P.valid v
  have hBoundB : bound (cell u) ≤ B :=
    single_le_sum (fun c _ => Nat.zero_le (bound c)) (mem_univ (cell u))
  have hCard : (n ∩ frozen).card ≤ diagram.card := record_blocked_card cell adj hNoLoop huv diagram
  have hStep : ((n ∩ frozen).card + 1) * bound (cell u) < (P.degrees u j - P.degrees v j).natAbs :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.add_le_add_right hCard 1) hBoundB) hLarge
  obtain ⟨s,x,y,hs,_,_,hx,hy,hSum,hDecrease⟩ :=
    hBound (cell u) n frozen cell (P.label u) (P.label v)
      (P.degrees u) (P.degrees v) (P.valid u) hRow j hStep
  obtain ⟨P',hD,hCounts,hLess⟩ :=
    record_global_move cell adj hNoLoop through P diagram huv hne s x y hs hx hy hSum hDecrease
  have hP' : admissible P' := ⟨fun a b h => (hD a b h).trans (hP.1 a b h),
    fun c j => (hCounts c j).trans (hP.2 c j)⟩
  have hFind := Nat.find_min' hExists ⟨P',hP',rfl⟩
  rw [← hMin] at hFind
  have hn := Int.toNat_of_nonneg (hNonneg P)
  have hn' := Int.toNat_of_nonneg (hNonneg P')
  omega

#print axioms record_blocked_card
#print axioms record_balance_edge_labeling

end DLP.PaperC
