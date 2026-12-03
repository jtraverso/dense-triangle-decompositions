module

public import S10PotentialNormalForm

@[expose] public section

/-!
# Actual graph data for the mixed-host S10 argument

The bounds in `MixedData` concern present graph edges and their actual
triangle completions. Values of `f` on absent pairs carry no load bound.
-/

namespace DLP.S10MixedCore

open DLP.S11Density

variable {V : Type*}

def badBit (f : V → V → Bool) (p : V → Bool) (u v w : V) : Bool :=
  DLP.S10FractionalCover.triangleBit (f u v) (f u w) (f v w) (p u) (p v) (p w)

def rowProduct (f : V → V → Bool) (u v x : V) : Bool :=
  Bool.xor (f u x) (f v x)

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def commonNeighbors (u v : V) : Finset V :=
  Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj v x)

def commonThree (u v w : V) : Finset V :=
  Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj v x ∧ G.Adj w x)

def badNeighbors (f : V → V → Bool) (p : V → Bool) (u v : V) : Finset V :=
  Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj v x ∧ badBit f p u v x = true)

def rowPart (f : V → V → Bool) (u v : V) (s : Bool) : Finset V :=
  (commonNeighbors G u v).filter (fun x => rowProduct f u v x = s)

def Twin (f : V → V → Bool) (p : V → Bool) (u v : V) : Prop :=
  p u = p v ∧ ∃ s : Bool, ∀ x ∈ commonNeighbors G u v, rowProduct f u v x = s

structure MixedData (f : V → V → Bool) (p : V → Bool) where
  D : ℕ
  M : ℕ
  symmetric : ∀ u v, f u v = f v u
  diagonal : ∀ u, f u u = false
  missing : ∀ u, (closedMissing G u).card ≤ D
  bad : ∀ u v, G.Adj u v → (badNeighbors G f p u v).card ≤ M

@[simp] theorem mem_commonNeighbors (u v x : V) :
    x ∈ commonNeighbors G u v ↔ G.Adj u x ∧ G.Adj v x := by
  simp [commonNeighbors]

@[simp] theorem mem_commonThree (u v w x : V) :
    x ∈ commonThree G u v w ↔ G.Adj u x ∧ G.Adj v x ∧ G.Adj w x := by
  simp [commonThree]

@[simp] theorem mem_badNeighbors (f : V → V → Bool) (p : V → Bool) (u v x : V) :
    x ∈ badNeighbors G f p u v ↔
      G.Adj u x ∧ G.Adj v x ∧ badBit f p u v x = true := by
  simp [badNeighbors]

@[simp] theorem mem_rowPart (f : V → V → Bool) (u v x : V) (s : Bool) :
    x ∈ rowPart G f u v s ↔
      (G.Adj u x ∧ G.Adj v x) ∧ rowProduct f u v x = s := by
  simp [rowPart]

theorem commonNeighbors_card_lower {f : V → V → Bool} {p : V → Bool}
    (h : MixedData G f p) (u v : V) :
    Fintype.card V ≤ (commonNeighbors G u v).card + 2 * h.D := by
  classical
  have hcover : (Finset.univ : Finset V) ⊆
      (commonNeighbors G u v ∪ closedMissing G u) ∪ closedMissing G v := by
    intro x _
    by_cases hu : G.Adj u x
    · by_cases hv : G.Adj v x
      · simp [hu, hv]
      · simp [hv]
    · simp [hu]
  have hcard := Finset.card_le_card hcover
  have hfirst := Finset.card_union_le (commonNeighbors G u v) (closedMissing G u)
  have hsecond := Finset.card_union_le
    (commonNeighbors G u v ∪ closedMissing G u) (closedMissing G v)
  have hu := h.missing u
  have hv := h.missing v
  simp only [Finset.card_univ] at hcard
  omega

theorem commonThree_card_lower {f : V → V → Bool} {p : V → Bool}
    (h : MixedData G f p) (u v w : V) :
    Fintype.card V ≤ (commonThree G u v w).card + 3 * h.D := by
  classical
  have hcover : (Finset.univ : Finset V) ⊆
      ((commonThree G u v w ∪ closedMissing G u) ∪ closedMissing G v) ∪
        closedMissing G w := by
    intro x _
    by_cases hu : G.Adj u x
    · by_cases hv : G.Adj v x
      · by_cases hw : G.Adj w x
        · simp [hu, hv, hw]
        · simp [hw]
      · simp [hv]
    · simp [hu]
  have hcard := Finset.card_le_card hcover
  have h₁ := Finset.card_union_le (commonThree G u v w) (closedMissing G u)
  have h₂ := Finset.card_union_le
    (commonThree G u v w ∪ closedMissing G u) (closedMissing G v)
  have h₃ := Finset.card_union_le
    ((commonThree G u v w ∪ closedMissing G u) ∪ closedMissing G v)
    (closedMissing G w)
  have hu := h.missing u
  have hv := h.missing v
  have hw := h.missing w
  simp only [Finset.card_univ] at hcard
  omega

theorem commonThree_nonempty {f : V → V → Bool} {p : V → Bool}
    (h : MixedData G f p) (hdense : 3 * h.D < Fintype.card V) (u v w : V) :
    (commonThree G u v w).Nonempty := by
  have hc := commonThree_card_lower G h u v w
  apply Finset.card_pos.mp
  omega

end DLP.S10MixedCore
