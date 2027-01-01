module

public import DLP.Trades

@[expose] public section

/-! The cycle transformer of Lee, Lemma 4.8. An index labels a directed
occurrence of an edge and `next` sends it to the next edge of its cycle.
The two root maps may identify vertices, but must distinguish root edges. -/

noncomputable section
namespace DLP.Published.Lee.Transformer
open Finset Classical TypedTriangle DLP.Trades

inductive Vertex (A B I : Type) where
  | left : A → Vertex A B I
  | right : B → Vertex A B I
  | x : I → Vertex A B I
  | y : I → Vertex A B I
  | z : I → Vertex A B I

inductive EdgeKind where
  | leftRoot | rightRoot
  | lx | lnext | ly | lz | rx | rnext | ry | rz | xy | yz | zx
  deriving DecidableEq

inductive Slot where
  | root | middle | near | far
  deriving DecidableEq

open Vertex EdgeKind
variable {A B I : Type}

def edge (l : I → A) (r : I → B) (next : Equiv.Perm I) (k : EdgeKind) (i : I) :
    Sym2 (Vertex A B I) :=
  match k with
  | leftRoot => s(left (l i), left (l (next i)))
  | rightRoot => s(right (r i), right (r (next i)))
  | lx => s(left (l i), x i)
  | lnext => s(left (l i), x (next i))
  | ly => s(left (l i), y i)
  | lz => s(left (l i), z i)
  | rx => s(right (r i), x i)
  | rnext => s(right (r i), x (next i))
  | ry => s(right (r i), y i)
  | rz => s(right (r i), z i)
  | xy => s(x i, y i)
  | yz => s(y i, z i)
  | zx => s(z i, x (next i))

def triangle (l : I → A) (r : I → B) (next : Equiv.Perm I) (rightMode : Bool)
    (slot : Slot) (i : I) : Finset (Vertex A B I) :=
  match rightMode, slot with
  | true, .root => {right (r i), right (r (next i)), x (next i)}
  | true, .middle => {right (r i), y i, z i}
  | true, .near => {left (l i), x i, y i}
  | true, .far => {left (l i), z i, x (next i)}
  | false, .root => {left (l i), left (l (next i)), x (next i)}
  | false, .middle => {left (l i), y i, z i}
  | false, .near => {right (r i), x i, y i}
  | false, .far => {right (r i), z i, x (next i)}

def selectedRoot (rightMode : Bool) : EdgeKind := if rightMode then rightRoot else leftRoot

def kinds (rightMode : Bool) (slot : Slot) : Finset EdgeKind :=
  match rightMode, slot with
  | true, .root => {rightRoot, rnext, rx}
  | true, .middle => {ry, rz, yz}
  | true, .near => {lx, ly, xy}
  | true, .far => {lz, lnext, zx}
  | false, .root => {leftRoot, lnext, lx}
  | false, .middle => {ly, lz, yz}
  | false, .near => {rx, ry, xy}
  | false, .far => {rz, rnext, zx}

-- In a root triangle the edge from the successor root to its own x vertex
-- has the successor index. The other eleven edges keep the given index.
def edgeIndex (next : Equiv.Perm I) (rightMode : Bool) (slot : Slot) (k : EdgeKind) : Equiv.Perm I :=
  if (rightMode = true ∧ slot = .root ∧ k = rx) ∨
    (rightMode = false ∧ slot = .root ∧ k = lx) then next else Equiv.refl I

theorem triangle_card (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (hl : ∀ i, l i ≠ l (next i)) (hr : ∀ i, r i ≠ r (next i))
    (m : Bool) (slot : Slot) (i : I) : (triangle l r next m slot i).card = 3 := by
  cases m <;> cases slot <;> simp [triangle, card_insert_of_notMem, hl, hr]

theorem triangle_edges (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (hl : ∀ i, l i ≠ l (next i)) (hr : ∀ i, r i ≠ r (next i))
    (m : Bool) (slot : Slot) (i : I) :
    triEdges (triangle l r next m slot i) =
      (kinds m slot).image (fun k => edge l r next k (edgeIndex next m slot k i)) := by
  cases m <;> cases slot <;>
    simp [triangle, kinds, edgeIndex, edge, triEdges_triple, hl, hr]

theorem edge_injective (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (hl : ∀ i, l i ≠ l (next i)) (hr : ∀ i, r i ≠ r (next i))
    (hL : Function.Injective (fun i => s(l i, l (next i))))
    (hR : Function.Injective (fun i => s(r i, r (next i)))) :
    Function.Injective (fun ki : EdgeKind × I => edge l r next ki.1 ki.2) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ hab
  cases a <;> cases b <;> simp only [edge, Sym2.eq_iff, Vertex.left.injEq,
    Vertex.right.injEq, Vertex.x.injEq, Vertex.y.injEq, Vertex.z.injEq, reduceCtorEq,
    false_and, and_false, or_false, Prod.mk.injEq, true_and, Equiv.apply_eq_iff_eq] at *
  all_goals try tauto
  all_goals try (exact hL (Sym2.eq_iff.mpr hab))
  all_goals try (exact hR (Sym2.eq_iff.mpr hab))
  all_goals
    obtain ⟨he, hi⟩ := hab
    first | subst i | subst j
    first | exact hl _ he | exact hl _ he.symm | exact hr _ he | exact hr _ he.symm

def slots : Finset Slot := {.root, .middle, .near, .far}

@[simp] theorem mem_slots (s : Slot) : s ∈ slots := by cases s <;> simp [slots]

def modes [Fintype I] (l : I → A) (r : I → B) (next : Equiv.Perm I) (m : Bool) :
    Finset (Finset (Vertex A B I)) :=
  (slots ×ˢ univ).image fun si : Slot × I => triangle l r next m si.1 si.2

def edgeFamily [Fintype I] (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (ks : Finset EdgeKind) : Finset (Sym2 (Vertex A B I)) :=
  (ks ×ˢ univ).image fun ki : EdgeKind × I => edge l r next ki.1 ki.2

def internalKinds : Finset EdgeKind := {lx, lnext, ly, lz, rx, rnext, ry, rz, xy, yz, zx}

theorem kinds_subset (m : Bool) (slot : Slot) {k : EdgeKind} (hk : k ∈ kinds m slot) :
    k ∈ insert (selectedRoot m) internalKinds := by
  cases m <;> cases slot <;> cases k <;> simp_all [kinds, selectedRoot, internalKinds]

theorem kinds_unique (m : Bool) {slot other : Slot} {k : EdgeKind}
    (h : k ∈ kinds m slot) (h' : k ∈ kinds m other) : slot = other := by
  cases m <;> cases slot <;> cases other <;> cases k <;> simp_all [kinds]

theorem kinds_cover (m : Bool) {k : EdgeKind} (hk : k ∈ insert (selectedRoot m) internalKinds) :
    ∃ slot, k ∈ kinds m slot := by
  cases m <;> cases k <;> simp_all [selectedRoot, internalKinds]
  all_goals first
    | (refine ⟨.root, ?_⟩; simp [kinds]; done)
    | (refine ⟨.middle, ?_⟩; simp [kinds]; done)
    | (refine ⟨.near, ?_⟩; simp [kinds]; done)
    | (refine ⟨.far, ?_⟩; simp [kinds]; done)

theorem mode_cover [Fintype I] (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (hl : ∀ i, l i ≠ l (next i)) (hr : ∀ i, r i ≠ r (next i)) (m : Bool) :
    (modes l r next m).biUnion triEdges =
      edgeFamily l r next (insert (selectedRoot m) internalKinds) := by
  ext e
  constructor
  · intro he
    obtain ⟨t, ht, het⟩ := mem_biUnion.mp he
    obtain ⟨⟨slot, i⟩, _, rfl⟩ := mem_image.mp ht
    rw [triangle_edges l r next hl hr] at het
    obtain ⟨k, hk, rfl⟩ := mem_image.mp het
    exact mem_image.mpr ⟨(k, edgeIndex next m slot k i),
      mem_product.mpr ⟨kinds_subset m slot hk, mem_univ _⟩, rfl⟩
  · intro he
    obtain ⟨⟨k, j⟩, hkj, rfl⟩ := mem_image.mp he
    obtain ⟨slot, hk⟩ := kinds_cover m (mem_product.mp hkj).1
    let i := (edgeIndex next m slot k).symm j
    refine mem_biUnion.mpr ⟨triangle l r next m slot i,
      mem_image.mpr ⟨(slot, i), mem_product.mpr ⟨mem_slots _, mem_univ _⟩, rfl⟩, ?_⟩
    rw [triangle_edges l r next hl hr]
    exact mem_image.mpr ⟨k, hk, congrArg (edge l r next k) ((edgeIndex next m slot k).apply_symm_apply j)⟩

theorem mode_disjoint [Fintype I] (l : I → A) (r : I → B) (next : Equiv.Perm I)
    (hl : ∀ i, l i ≠ l (next i)) (hr : ∀ i, r i ≠ r (next i))
    (hL : Function.Injective (fun i => s(l i, l (next i))))
    (hR : Function.Injective (fun i => s(r i, r (next i)))) (m : Bool) :
    (↑(modes l r next m) : Set (Finset (Vertex A B I))).PairwiseDisjoint triEdges := by
  intro t ht u hu htu
  obtain ⟨⟨slot, i⟩, _, rfl⟩ := mem_image.mp ht
  obtain ⟨⟨other, j⟩, _, rfl⟩ := mem_image.mp hu
  apply disjoint_left.mpr
  intro e he hf
  rw [triangle_edges l r next hl hr] at he hf
  obtain ⟨k, hk, hke⟩ := mem_image.mp he
  obtain ⟨q, hq, hqe⟩ := mem_image.mp hf
  have hinj := edge_injective l r next hl hr hL hR
  have h := @hinj (k, edgeIndex next m slot k i) (q, edgeIndex next m other q j) (hke.trans hqe.symm)
  have hkq : k = q := congrArg Prod.fst h
  subst q
  have hs : slot = other := kinds_unique m hk hq
  subst other
  have hind : edgeIndex next m slot k i = edgeIndex next m slot k j := congrArg Prod.snd h
  have hij : i = j := (edgeIndex next m slot k).injective hind
  subst j
  exact htu rfl

end DLP.Published.Lee.Transformer

#print axioms DLP.Published.Lee.Transformer.triangle_card
#print axioms DLP.Published.Lee.Transformer.edge_injective
#print axioms DLP.Published.Lee.Transformer.mode_cover
#print axioms DLP.Published.Lee.Transformer.mode_disjoint
