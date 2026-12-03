import ThreeBlockReservePairLedger

namespace DLP.PaperC

open Finset
open scoped Classical NNReal

noncomputable section

/-- The cells of an actual group are the fibres of the cell map. -/
abbrev ReserveFibre {V C : Type*} (cell : V → C) (x : C) := {u : V // cell u = x}

variable {V C L : Type*} [Fintype V] [Fintype C] [LinearOrder C]
variable {cell : V → C} {pairs : Finset (C × C)}

/-- Each present pair is listed once, from the lower to the higher cell. -/
structure ReserveGroupLedger (cell : V → C) (pairs : Finset (C × C)) (L : Type*) where
  ordered : ∀ p ∈ pairs, p.1 < p.2
  pair : ∀ p : pairs, ReservePairLedger (ReserveFibre cell p.1.1) (ReserveFibre cell p.1.2) L

namespace ReserveGroupLedger

variable (G : ReserveGroupLedger cell pairs L)

def pairOf (cell : V → C) : Sym2 V → C × C :=
  Sym2.lift ⟨fun u v => (min (cell u) (cell v),max (cell u) (cell v)),
    fun u v => by simp only [min_comm,max_comm]⟩

theorem pairOf_apply (cell : V → C) (u v : V) (h : cell u ≤ cell v) :
    pairOf cell s(u,v) = (cell u,cell v) := by
  change (min (cell u) (cell v),max (cell u) (cell v)) = (cell u,cell v)
  rw [min_eq_left h,max_eq_right h]

theorem pairOf_fibre (G : ReserveGroupLedger cell pairs L) (p : pairs) (r : ReserveFibre cell p.1.1)
    (c : ReserveFibre cell p.1.2) : pairOf cell s(r.1,c.1) = p.1 := by
  have h : cell r.1 ≤ cell c.1 := by rw [r.2,c.2]; exact (G.ordered p.1 p.2).le
  rw [pairOf_apply cell _ _ h,r.2,c.2]

def live (u v : V) : Prop :=
  if h : (cell u,cell v) ∈ pairs then (G.pair ⟨_,h⟩).live ⟨u,rfl⟩ ⟨v,rfl⟩
  else if h : (cell v,cell u) ∈ pairs then (G.pair ⟨_,h⟩).live ⟨v,rfl⟩ ⟨u,rfl⟩
  else False

theorem live_symm (u v : V) : G.live u v ↔ G.live v u := by
  unfold live
  by_cases h : (cell u,cell v) ∈ pairs
  · have hf : (cell v,cell u) ∉ pairs := fun h' =>
      (G.ordered _ h).asymm (G.ordered _ h')
    simp only [dif_pos h,dif_neg hf]
  · by_cases hf : (cell v,cell u) ∈ pairs <;> simp [h,hf]

theorem live_fibre (p : pairs) (r : ReserveFibre cell p.1.1) (c : ReserveFibre cell p.1.2) :
    G.live r.1 c.1 ↔ (G.pair p).live r c := by
  rcases p with ⟨⟨x,y⟩,hp⟩
  rcases r with ⟨u,hu⟩
  rcases c with ⟨v,hv⟩
  dsimp at hu hv
  subst x
  subst y
  simp only [live,dite_eq_left hp]

def edgeLabels (fallback : L) (e : Sym2 V) : Finset L :=
  if hp : pairOf cell e ∈ pairs then (G.pair ⟨_,hp⟩).labels else {fallback}

theorem edgeLabels_pair (fallback : L) {e : Sym2 V} (p : pairs)
    (he : pairOf cell e = p.1) : G.edgeLabels fallback e = (G.pair p).labels := by
  unfold edgeLabels
  have hp : pairOf cell e ∈ pairs := he ▸ p.2
  rw [dif_pos hp]
  exact congrArg (fun q => (G.pair q).labels) (Subtype.ext he)

def initial (fallback : L) (e : Sym2 V) : G.edgeLabels fallback e := by
  apply Classical.choice
  change Nonempty (↥(G.edgeLabels fallback e))
  rw [Finset.nonempty_coe_sort]
  unfold edgeLabels
  split
  · exact (G.pair ⟨_,‹_›⟩).nonempty
  · simp

def edgeRate (fallback : L) (e : Sym2 V) (l : G.edgeLabels fallback e) : ℝ≥0 :=
  if hp : pairOf cell e ∈ pairs then
    (G.pair ⟨_,hp⟩).rate ⟨l.1,by simpa only [edgeLabels,dif_pos hp] using l.2⟩
  else 1

theorem edgeRate_pair (fallback : L) {e : Sym2 V} (p : pairs)
    (he : pairOf cell e = p.1) (l : G.edgeLabels fallback e) :
    G.edgeRate fallback e l = (G.pair p).rate
      ⟨l.1,by simpa only [G.edgeLabels_pair fallback p he] using l.2⟩ := by
  rcases p with ⟨p,hp⟩
  dsimp at he
  subst p
  simp only [edgeRate,dite_eq_left hp]

theorem edgeRate_norm (fallback : L)
    (hNorm : ∀ p : pairs, ∑ l, (G.pair p).rate l = 1) (e : Sym2 V) :
    ∑ l, G.edgeRate fallback e l = 1 := by
  by_cases hp : pairOf cell e ∈ pairs
  · let p : pairs := ⟨_,hp⟩
    have he := G.edgeLabels_pair fallback p rfl
    let f : G.edgeLabels fallback e ≃ (G.pair p).labels :=
      ⟨fun l => ⟨l.1,he ▸ l.2⟩,fun l => ⟨l.1,he.symm ▸ l.2⟩,fun _ => rfl,fun _ => rfl⟩
    have hf : ∀ l, G.edgeRate fallback e l = (G.pair p).rate (f l) := by
      intro l
      rw [G.edgeRate_pair fallback p rfl]
      rfl
    simp_rw [hf]
    rw [f.sum_comp]
    exact hNorm p
  · have hh : G.edgeLabels fallback e = {fallback} := by simp [edgeLabels,hp]
    simp [edgeRate,hp,hh,← Fintype.card_coe]

def seed (fallback : L) (sample : ∀ e, G.edgeLabels fallback e)
    (p : pairs) (r : ReserveFibre cell p.1.1) (c : ReserveFibre cell p.1.2) :
    (G.pair p).labels :=
  let a := sample s(r.1,c.1)
  ⟨a.1,by simpa only [G.edgeLabels_pair fallback p (G.pairOf_fibre p r c)] using a.2⟩

end ReserveGroupLedger

#print axioms ReserveGroupLedger.pairOf_fibre
#print axioms ReserveGroupLedger.live_fibre
#print axioms ReserveGroupLedger.edgeRate_norm

end

end DLP.PaperC
