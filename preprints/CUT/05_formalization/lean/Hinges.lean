import Cut
import RequestProject.TypedTriangle.SlotAbsorber

noncomputable section
open Classical
namespace DLP.PaperD.Below
open Finset SimpleGraph NashWilliams18
set_option maxHeartbeats 3200000

/-- The constants in the hinge count can be fixed before the graph and
   the roots. Blocked sets may depend on the other three positions. -/
theorem robust_configs {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ρ/4096 ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Complex V) {d η : ℝ},
        N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → cutBound C ρ →
        ∀ u v a b : V, Function.Injective ![u,v,a,b] →
          C.graph.Adj u v → C.graph.Adj u a → C.graph.Adj v a →
          C.graph.Adj u b → C.graph.Adj v b →
        let t := ⌈4*h*C.order⌉₊
        let H := enlarge C.graph t
        let f : V ↪ V ⊕ Fin t := old t
        ∀ (B : Fin 4 → Quad (V ⊕ Fin t) → Finset (V ⊕ Fin t)),
          (∀ i x, ((B i x).card : ℝ) ≤ 100*h*C.order) →
          (∀ i x y, (∀ j, j ≠ i → coord x j = coord y j) → B i x = B i y) →
          ∃ x, (IsCfg mH1 H (f u) (f v) (f a) (f b) x ∨
                IsCfg mH2 H (f u) (f v) (f a) (f b) x ∨
                IsCfg mH2 H (f v) (f u) (f a) (f b) x) ∧
                ∀ i, coord x i ∉ B i x := by
  obtain ⟨α₀,ha₀,hcfg⟩ := lemma_14_4_configs
  let α := min α₀ (ρ/64)
  obtain ⟨c,hc,N,hN⟩ := hcfg α (lt_min ha₀ (by positivity)) (min_le_left _ _)
  let h := min (ρ/4096) (c/4096)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hrh : h ≤ ρ/4096 := min_le_left _ _
  have hch : h ≤ c/4096 := min_le_right _ _
  refine ⟨h,hh,hrh,max (max N 4) ⌈1/h⌉₊,?_⟩
  intro V _ _ C d η hn hd hd' hcut u v a b hinj huv hua hva hub hvb t H f B hB hBi
  have hn₁ := (le_max_left _ _).trans hn
  have hn₄ : 4 ≤ Fintype.card V := (le_max_right _ _).trans hn₁
  have hn₂ : 1/h ≤ C.order := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hn₃ : 1 ≤ C.order*h := (div_le_iff₀ hh).mp hn₂
  have hn₀ : 0 < C.order := C.order_pos u
  have hnρ : 16 ≤ ρ*C.order^2 := by
    have hn₅ : 4 ≤ C.order := by unfold Complex.order; exact_mod_cast hn₄
    have h₁ : 4096 ≤ ρ*C.order := by linarith only [hn₃,mul_le_mul_of_nonneg_right hrh hn₀.le]
    linarith only [mul_le_mul_of_nonneg_right h₁ hn₀.le,hn₅]
  have ht : (t : ℝ) ≤ 5*h*C.order := by
    have ht' : (t : ℝ) < 4*h*C.order+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [ht',hn₃]
  have hcard : Fintype.card V ≤ Fintype.card (V ⊕ Fin t) := by simp
  have hinj' : Function.Injective ![f u,f v,f a,f b] := by
    have heq : ![f u,f v,f a,f b] = f ∘ ![u,v,a,b] := by funext i; fin_cases i <;> rfl
    rw [heq]
    exact f.injective.comp hinj
  have hbig := hN _ H (((le_max_left _ _).trans hn₁).trans hcard)
    (enlarged_degree C hd hd' t (Nat.le_ceil _) hn₄)
    (enlarged_nonextremal C hcut hr hr' (min_le_right _ _) hrh t ht hnρ)
    (f u) (f v) (f a) (f b) hinj' huv hua hva hub hvb
  let k := ⌊100*h*C.order⌋₊
  have hk : ∀ i x, (B i x).card ≤ k := fun i x => Nat.le_floor (hB i x)
  let m := Fintype.card (V ⊕ Fin t)
  have hm : C.order ≤ (m : ℝ) := Nat.cast_le.mpr hcard
  have hm' : 0 < (m : ℝ) := hn₀.trans_le hm
  have hbound : 4*((m : ℝ)^3*k) < c*(m : ℝ)^4 := by
    have hk' : (k : ℝ) ≤ 100*h*C.order := Nat.floor_le (by positivity)
    have hk'' : 4*(k : ℝ) < c*m := by
      linarith only [hk',mul_le_mul_of_nonneg_right hch hn₀.le,
        mul_le_mul_of_nonneg_left hm hc.le,mul_pos hc hn₀]
    linarith only [mul_lt_mul_of_pos_right hk'' (pow_pos hm' 3)]
  have go (M : Finset (Sym2 (Fin 8))) (p q : V ⊕ Fin t)
      (hg : c*(m : ℝ)^4 ≤ cfgCount M H p q (f a) (f b)) :
      ∃ x, IsCfg M H p q (f a) (f b) x ∧ ∀ i, coord x i ∉ B i x := by
    exact clean_configuration B k hk hBi (by exact_mod_cast hbound.trans_le hg)
  rcases hbig with h₁|h₂|h₃
  · obtain ⟨x,hx,hb⟩ := go _ _ _ h₁
    exact ⟨x,Or.inl hx,hb⟩
  · obtain ⟨x,hx,hb⟩ := go _ _ _ h₂
    exact ⟨x,Or.inr (Or.inl hx),hb⟩
  · obtain ⟨x,hx,hb⟩ := go _ _ _ h₃
    exact ⟨x,Or.inr (Or.inr hx),hb⟩

#print axioms robust_configs

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A private vertex must avoid occupied edges and complete all permitted
    pairs in the other seven positions. -/
def block (C : Complex V) (Q : SimpleGraph V) (Z U : Finset V) : Finset V :=
  Z ∪ U.biUnion (fun v => Q.neighborFinset v) ∪
  (U ×ˢ U).biUnion (fun p => if C.graph.Adj p.1 p.2 then C.missing p.1 p.2 else ∅)

lemma block_size (C : Complex V) {d η h : ℝ} (hd : C.Dense d η) (he : η ≤ h)
    (hh : 0 < h) (Q : SimpleGraph V) (Z U : Finset V)
    (hQ : ∀ v, ((Q.neighborFinset v).card : ℝ) ≤ h*C.order)
    (hZ : (Z.card : ℝ) ≤ 2*h*C.order) (hU : U.card ≤ 7) :
    ((block C Q Z U).card : ℝ) ≤ 58*h*C.order := by
  let k := ⌊h*C.order⌋₊
  have hk : (k : ℝ) ≤ h*C.order := Nat.floor_le (mul_nonneg hh.le C.order_nonneg)
  let M (p : V × V) := if C.graph.Adj p.1 p.2 then C.missing p.1 p.2 else ∅
  have hm : ∀ p ∈ U ×ˢ U, (M p).card ≤ k := by
    intro p _
    unfold M
    split
    next hp => exact Nat.le_floor ((hd.missing _ _ hp).trans
      (mul_le_mul_of_nonneg_right he C.order_nonneg))
    next => simp
  have hm' := card_biUnion_le_card_mul (U ×ˢ U) M k hm
  rw [card_product] at hm'
  have hg := card_biUnion_le_card_mul U (fun v => Q.neighborFinset v) k
    (fun v _ => Nat.le_floor (hQ v))
  have hb : (block C Q Z U).card ≤ Z.card + 7*k + (7*7)*k :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left
        (hg.trans (Nat.mul_le_mul_right _ hU)) _))
      (hm'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hU hU))))
  have hb' : ((block C Q Z U).card : ℝ) ≤ Z.card + 7*(k : ℝ) + 7*7*k := by
    exact_mod_cast hb
  linarith only [hb',hk,hZ]

def pool (T : Finset V) (p : Fin 4 → V) (i : Fin 4) :=
  T ∪ (univ.erase i).image p

structure Clean (C : Complex V) (Q : SimpleGraph V) (Z T : Finset V) (p : Fin 4 → V) : Prop where
  fresh : ∀ i, p i ∉ Z
  free : ∀ i, ∀ a ∈ pool T p i, ¬ Q.Adj a (p i)
  allowed : ∀ i, ∀ a ∈ pool T p i, ∀ b ∈ pool T p i,
    C.graph.Adj a b → C.graph.Adj a (p i) → C.graph.Adj b (p i) → C.Tri a b (p i)

lemma clean_of_block (C : Complex V) (Q : SimpleGraph V) (Z T : Finset V)
    (p : Fin 4 → V) (hb : ∀ i, p i ∉ block C Q Z (pool T p i)) : Clean C Q Z T p := by
  constructor
  · exact fun i hi => hb i (mem_union_left _ (mem_union_left _ hi))
  · intro i a ha hadj
    exact hb i (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨a,ha,(Q.mem_neighborFinset _ _).mpr hadj⟩)))
  · intro i a ha b hb' hab hap hbp
    by_contra hn
    apply hb i
    apply mem_union_right
    refine mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb'⟩,?_⟩
    simp only [hab,ite_true]
    exact mem_sdiff.mpr ⟨C.mem_common.mpr ⟨hap,hbp⟩,fun hx => hn (C.mem_link.mp hx)⟩

def project (w : V) {t : ℕ} : V ⊕ Fin t → V := Sum.elim id (fun _ => w)

def exclusions (C : Complex V) (Q : SimpleGraph V) (Z T : Finset V) (w : V)
    (t : ℕ) (i : Fin 4) (x : Quad (V ⊕ Fin t)) :=
  univ.map (extra V t) ∪
    (block C Q Z (pool T (project w ∘ coord x) i)).map (old t)

lemma exclusions_independent (C : Complex V) (Q : SimpleGraph V) (Z T : Finset V) (w : V)
    (t : ℕ) (i : Fin 4) (x y : Quad (V ⊕ Fin t))
    (h : ∀ j, j ≠ i → coord x j = coord y j) :
    exclusions C Q Z T w t i x = exclusions C Q Z T w t i y := by
  have he : pool T (project w ∘ coord x) i = pool T (project w ∘ coord y) i := by
    unfold pool
    rw [image_congr (show ∀ j ∈ univ.erase i,
      (project w ∘ coord x) j = (project w ∘ coord y) j from
      fun j hj => congrArg (project w) (h j (mem_erase.mp hj).1))]
  unfold exclusions
  rw [he]

lemma exclusions_size (C : Complex V) {d η h : ℝ} (hd : C.Dense d η) (he : η ≤ h)
    (hh : 0 < h) (Q : SimpleGraph V) (Z T : Finset V)
    (hQ : ∀ v, ((Q.neighborFinset v).card : ℝ) ≤ h*C.order)
    (hZ : (Z.card : ℝ) ≤ 2*h*C.order) (hT : T.card ≤ 4)
    (w : V) (t : ℕ) (ht : (t : ℝ) ≤ 5*h*C.order) (i : Fin 4) (x : Quad (V ⊕ Fin t)) :
    ((exclusions C Q Z T w t i x).card : ℝ) ≤ 100*h*C.order := by
  let U := pool T (project w ∘ coord x) i
  have hu : U.card ≤ 7 := by
    refine (card_union_le _ _).trans ((Nat.add_le_add hT card_image_le).trans ?_)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have hb := block_size C hd he hh Q Z U hQ hZ hu
  have hl := card_union_le (univ.map (extra V t)) ((block C Q Z U).map (old t))
  rw [card_map,card_map,card_univ,Fintype.card_fin] at hl
  refine (Nat.cast_le.mpr hl).trans ?_
  rw [Nat.cast_add]
  linarith only [hb,ht,mul_nonneg hh.le C.order_nonneg]

omit [Fintype V] [DecidableEq V] in
lemma pull_config {M : Finset (Sym2 (Fin 8))} {G : SimpleGraph V} {u v a b : V} {t : ℕ}
    {x : Quad (V ⊕ Fin t)} (hx : IsCfg M (enlarge G t) (.inl u) (.inl v) (.inl a) (.inl b) x)
    (p : Fin 4 → V) (hp : ∀ i, coord x i = Sum.inl (p i)) :
    IsCfg M G u v a b (pack p) := by
  have he : cfgVec (.inl u) (.inl v) (.inl a) (.inl b) x =
      old t ∘ cfgVec u v a b (pack p) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hp 0
    · exact hp 1
    · exact hp 2
    · exact hp 3
  obtain ⟨hh,hg⟩ := hx
  rw [he] at hh hg
  exact ⟨fun _ _ h => hh (congrArg (old t) h),fun i j h => hg i j h⟩

theorem private_configs {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ρ/4096 ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] [DecidableEq V] (C : Complex V) {d η : ℝ},
        N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
        ∀ u v a b : V, Function.Injective ![u,v,a,b] →
          C.graph.Adj u v → C.graph.Adj u a → C.graph.Adj v a →
          C.graph.Adj u b → C.graph.Adj v b →
        ∀ (Q : SimpleGraph V) (Z : Finset V),
          (∀ w, ((Q.neighborFinset w).card : ℝ) ≤ h*C.order) →
          (Z.card : ℝ) ≤ 2*h*C.order →
          ∃ p : Fin 4 → V, Clean C Q Z {u,v,a,b} p ∧
            (IsCfg mH1 C.graph u v a b (pack p) ∨
             IsCfg mH2 C.graph u v a b (pack p) ∨
             IsCfg mH2 C.graph v u a b (pack p)) := by
  obtain ⟨h,hh,hrh,N,hN⟩ := robust_configs hr hr'
  refine ⟨h,hh,hrh,max N ⌈1/h⌉₊,?_⟩
  intro V _ _ C d η hn hd hd' he hc u v a b hinj huv hua hva hub hvb Q Z hQ hZ
  let t := ⌈4*h*C.order⌉₊
  have hn₂ : 1/h ≤ C.order := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hn₀ : 0 < C.order := C.order_pos u
  have ht : (t : ℝ) ≤ 5*h*C.order := by
    have ht' : (t : ℝ) < 4*h*C.order+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [ht',(div_le_iff₀ hh).mp hn₂]
  let T : Finset V := {u,v,a,b}
  have hT : T.card ≤ 4 := by
    unfold T
    have h₁ := card_insert_le u ({v,a,b} : Finset V)
    have h₂ := card_insert_le v ({a,b} : Finset V)
    have h₃ := card_insert_le a ({b} : Finset V)
    rw [card_singleton] at h₃
    omega
  obtain ⟨x,hx,hb⟩ := hN V C ((le_max_left _ _).trans hn) hd hd' hc u v a b hinj
    huv hua hva hub hvb (exclusions C Q Z T u t)
    (exclusions_size C hd he hh Q Z T hQ hZ hT u t ht) (exclusions_independent C Q Z T u t)
  let p := project u ∘ coord x
  have hp : ∀ i, coord x i = Sum.inl (p i) := by
    intro i
    unfold p
    simp only [Function.comp_apply]
    cases h : coord x i with
    | inl => rfl
    | inr j =>
      exact (hb i (mem_union_left _ (mem_map.mpr ⟨j,mem_univ _,h.symm⟩))).elim
  refine ⟨p,clean_of_block C Q Z T p ?_,?_⟩
  · intro i hi
    exact hb i (mem_union_right _ (mem_map.mpr ⟨p i,hi,(hp i).symm⟩))
  · rcases hx with h₁|h₂|h₃
    · exact Or.inl (pull_config h₁ p hp)
    · exact Or.inr (Or.inl (pull_config h₂ p hp))
    · exact Or.inr (Or.inr (pull_config h₃ p hp))

#print axioms private_configs

end
variable {V : Type} [Fintype V]
open TypedTriangle

def Permit (C : Complex V) (E : Finset (Sym2 V)) :=
  ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) E F

structure Hinge (C : Complex V) (S T : Finset V) (H : Finset (Sym2 V)) : Prop where
  sep : Disjoint H (triEdges S ∪ triEdges T)
  left : Permit C (H ∪ (triEdges S \ triEdges T))
  right : Permit C (H ∪ (triEdges T \ triEdges S))

/-- Replacing one ordinary triangle by a permitted neighbour. Neither the
    original triangle nor any of the other catalogue triangles need be permitted. -/
theorem Hinge.single {C : Complex V} {S T : Finset V} {H : Finset (Sym2 V)}
    (hg : Hinge C S T H) (ht : T ∈ C.faces) :
    IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C)
      (H ∪ (triEdges T \ triEdges S)) (triEdges S) := by
  have hdis := disjoint_union_right.mp hg.sep
  obtain ⟨D,hD⟩ := hg.left
  have hT : IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
      (triEdges T) {T} := by
    refine ⟨?_,?_,by simp⟩
    · intro t h
      obtain rfl := mem_singleton.mp h
      exact (TypedEncoding.isAllowed_iff C _).mpr ht
    · intro t h t' h' hn
      exact (hn ((mem_singleton.mp h).trans (mem_singleton.mp h').symm)).elim
  have he : ∀ A B : Finset (Sym2 V), Disjoint (A \ B) B := by
    intro A B
    exact Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  refine ⟨disjoint_union_left.mpr ⟨hdis.1,he _ _⟩,hg.right,D ∪ {T},?_⟩
  have heq : H ∪ (triEdges T \ triEdges S) ∪ triEdges S =
      H ∪ (triEdges S \ triEdges T) ∪ triEdges T := by
    ext
    simp only [mem_union,mem_sdiff]
    tauto
  rw [heq]
  exact hD.union hT (disjoint_union_left.mpr ⟨hdis.2,he _ _⟩)

omit [Fintype V] in
lemma mem_pool {T : Finset V} {p : Fin 4 → V} {i : Fin 4} {a : V}
    (ha : a ∈ T ∪ univ.image p) (hne : a ≠ p i) : a ∈ pool T p i := by
  rcases mem_union.mp ha with ha|ha
  · exact mem_union_left _ ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact mem_union_right _ (mem_image.mpr ⟨j,mem_erase.mpr
    ⟨fun e => hne (congrArg p e),mem_univ _⟩,rfl⟩)

omit [Fintype V] in
lemma edges_agree (A : Finset V) : PartitionedTriangleAbsorption.triEdges A = triEdges A := by
  ext e
  induction e using Sym2.ind with
  | _ a b => rw [NashWilliams18.mk_mem_triEdges,mem_triEdges]

theorem permit_of_clean {C : Complex V} {Q : SimpleGraph V} {Z T : Finset V}
    {p : Fin 4 → V} (hc : Clean C Q Z T p) {E : Finset (Sym2 V)}
    (hG : E ⊆ C.graph.edgeFinset)
    (hs : ∀ e ∈ E, ∀ v ∈ e, v ∈ T ∪ univ.image p)
    (hp : ∀ A : Finset V, A.card = 3 → triEdges A ⊆ E → ∃ i, p i ∈ A)
    (h : PartitionedTriangleAbsorption.HasDecomp
      onePart K3fam E) :
    Permit C E := by
  obtain ⟨D,hD,hdis,he⟩ := h
  have efunc : (PartitionedTriangleAbsorption.triEdges : Finset V → _) = triEdges :=
    funext edges_agree
  rw [efunc] at hdis he
  refine ⟨D,?_,hdis,he⟩
  intro A hA
  have h₃ := (hD A hA).1
  have hsub : triEdges A ⊆ E := by
    rw [← he]
    exact fun e h => mem_biUnion.mpr ⟨A,hA,h⟩
  obtain ⟨i,hi⟩ := hp A h₃ hsub
  have ha : (A.erase (p i)).card = 2 := by rw [card_erase_of_mem hi,h₃]
  obtain ⟨a,b,hab,heq⟩ := card_eq_two.mp ha
  have hm : a ∈ A.erase (p i) ∧ b ∈ A.erase (p i) := by rw [heq]; simp
  obtain ⟨hai,ha⟩ := mem_erase.mp hm.1
  obtain ⟨hbi,hb⟩ := mem_erase.mp hm.2
  have he' := hsub (mem_triEdges.mpr ⟨ha,hb,hab⟩)
  have h₁ := mem_pool (hs _ he' a (by simp)) hai
  have h₂ := mem_pool (hs _ he' b (by simp)) hbi
  have hface := hc.allowed i a h₁ b h₂ (mem_edgeFinset.mp (hG he'))
    (mem_edgeFinset.mp (hG (hsub (mem_triEdges.mpr ⟨ha,hi,hai⟩))))
    (mem_edgeFinset.mp (hG (hsub (mem_triEdges.mpr ⟨hb,hi,hbi⟩))))
  apply (TypedEncoding.isAllowed_iff C _).mpr
  rw [← insert_erase hi,heq,insert_comm (p i) a,show ({p i,b} : Finset V) = {b,p i} by ext; simp [or_comm]]
  exact hface

lemma permit_side {C : Complex V} {Q : SimpleGraph V} {Z T S R : Finset V}
    {p : Fin 4 → V} (hc : Clean C Q Z T p) {H : Finset (Sym2 V)}
    (hG : H ⊆ C.graph.edgeFinset) (hS : C.graph.IsNClique 3 S) (hs : S ⊆ T)
    (he : ∃ e, e ∈ triEdges S ∧ e ∈ triEdges R)
    (hh : ∀ e ∈ H, ∀ v ∈ e, v ∈ T ∪ univ.image p)
    (hp : ∀ e ∈ H, ∃ i, p i ∈ e)
    (h : PartitionedTriangleAbsorption.HasDecomp onePart K3fam
      (H ∪ (triEdges S \ triEdges R))) :
    Permit C (H ∪ (triEdges S \ triEdges R)) := by
  apply permit_of_clean hc _ _ _ h
  · have hsub := triEdges_subset_of_isNClique hS
    rw [edges_agree] at hsub
    exact union_subset hG (sdiff_subset.trans hsub)
  · intro e hx v hv
    rcases mem_union.mp hx with hx|hx
    · exact hh e hx v hv
    apply mem_union_left
    apply hs
    have ha := (mem_sdiff.mp hx).1
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha,hb,_⟩ := mem_triEdges.mp ha
      exact (Sym2.mem_iff.mp hv).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
  · intro A hA hsub
    by_contra! hn
    have ha : triEdges A ⊆ triEdges S \ triEdges R := by
      intro e he
      rcases mem_union.mp (hsub he) with hx|hx
      · obtain ⟨i,hi⟩ := hp e hx
        apply False.elim
        apply hn i
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨ha,hb,_⟩ := mem_triEdges.mp he
          exact (Sym2.mem_iff.mp hi).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
      · exact hx
    obtain ⟨e,he₁,he₂⟩ := he
    have heq := eq_of_subset_of_card_le (ha.trans sdiff_subset)
      ((card_triEdges_three hS.card_eq).trans (card_triEdges_three hA).symm).le
    exact (mem_sdiff.mp (ha (heq.symm ▸ he₁))).2 he₂

/-- The model has no private edge wholly in the four roots. -/
lemma model_external (M : Finset (Sym2 (Fin 8))) (h : M = mH1 ∨ M = mH2) :
    M.card = 13 ∧ ∀ e ∈ M, ∃ j : Fin 4, (j.natAdd 4 : Fin 8) ∈ e := by
  rcases h with rfl|rfl <;> decide +kernel

def Usable (C : Complex V) (Q : SimpleGraph V) (Z S R : Finset V)
    (H : Finset (Sym2 V)) : Prop :=
  Hinge C S R H ∧ H.card ≤ 13 ∧ Disjoint H Q.edgeFinset ∧
  (∀ e ∈ H, ∃ v ∈ e, v ∉ Z) ∧
  (∀ e ∈ H, ∀ v ∈ e, v ∈ S ∨ v ∈ R ∨ v ∉ Z)

theorem usable_of_cfg_exact {C : Complex V} {Q : SimpleGraph V} {Z : Finset V}
    {p : Fin 4 → V} {u v a b : V} {M : Finset (Sym2 (Fin 8))}
    (hc : Clean C Q Z {u,v,a,b} p)
    (hS : C.graph.IsNClique 3 {u,v,a}) (hR : C.graph.IsNClique 3 {u,v,b})
    (hm : M = mH1 ∨ M = mH2) (hx : IsCfg M C.graph u v a b (pack p)) :
    ∃ H : Finset (Sym2 V), H.card = 13 ∧ Usable C Q Z {u,v,a} {u,v,b} H := by
  let T : Finset V := {u,v,a,b}
  let f := cfgVec u v a b (pack p)
  let H := M.image (Sym2.map f)
  have hh : PartitionedTriangleAbsorption.IsHinge onePart K3fam mT1 mT2 M := by
    rcases hm with rfl|rfl
    · exact model_hinge1
    · exact model_hinge2
  have hM : PartitionedTriangleAbsorption.vertSet M = univ := by
    rcases hm with rfl|rfl
    · exact vertSet_mH1
    · exact vertSet_mH2
  obtain ⟨hG,⟨hsep,h₁,h₂⟩,_⟩ := isHinge_of_cfg hh hM hx
  simp only [edges_agree] at hsep h₁ h₂
  have hfx (i : Fin 4) : f (i.natAdd 4) = p i := by fin_cases i <;> rfl
  have hf (i : Fin 8) : f i ∈ T ∪ univ.image p := by
    fin_cases i
    · exact mem_union_left _ (by change u ∈ T; simp [T])
    · exact mem_union_left _ (by change v ∈ T; simp [T])
    · exact mem_union_left _ (by change a ∈ T; simp [T])
    · exact mem_union_left _ (by change b ∈ T; simp [T])
    · exact mem_union_right _ (mem_image.mpr ⟨0,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨1,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨2,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨3,mem_univ _,rfl⟩)
  have hs : ∀ e ∈ H, ∀ w ∈ e, w ∈ T ∪ univ.image p := by
    intro e he w hw
    obtain ⟨i,j,_,rfl⟩ := mem_image_sym2_map.mp he
    exact (Sym2.mem_iff.mp hw).elim (fun h => h.symm ▸ hf i) (fun h => h.symm ▸ hf j)
  have hp : ∀ e ∈ H, ∃ i, p i ∈ e := by
    intro e he
    obtain ⟨i,j,hij,rfl⟩ := mem_image_sym2_map.mp he
    obtain ⟨k,hk⟩ := (model_external M hm).2 _ hij
    refine ⟨k,?_⟩
    rw [← hfx]
    exact Sym2.mem_iff.mpr (Or.imp (congrArg f) (congrArg f) (Sym2.mem_iff.mp hk))
  have huv := (is3Clique_triple_iff.mp hS).1.ne
  have he₁ : s(u,v) ∈ triEdges ({u,v,a} : Finset V) := mem_triEdges.mpr ⟨by simp,by simp,huv⟩
  have he₂ : s(u,v) ∈ triEdges ({u,v,b} : Finset V) := mem_triEdges.mpr ⟨by simp,by simp,huv⟩
  refine ⟨H, (card_image_of_injective M (Sym2.map.injective hx.1)).trans (model_external M hm).1,
    ⟨hsep,permit_side hc hG hS (by simp [subset_iff]) ⟨_,he₁,he₂⟩ hs hp h₁,
    permit_side hc hG hR (by simp [subset_iff]) ⟨_,he₂,he₁⟩ hs hp h₂⟩,
    card_image_le.trans (model_external M hm).1.le,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro e he hq
    obtain ⟨i,hi⟩ := hp _ he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : Q.Adj x y := mem_edgeFinset.mp hq
      rcases Sym2.mem_iff.mp hi with hi|hi
      · exact hc.free i y (mem_pool (hs _ he y (by simp)) (by rw [hi]; exact hxy.ne.symm))
          (by rw [hi]; exact hxy.symm)
      · exact hc.free i x (mem_pool (hs _ he x (by simp)) (by rw [hi]; exact hxy.ne))
          (by rw [hi]; exact hxy)
  · intro e he
    obtain ⟨i,hi⟩ := hp _ he
    exact ⟨p i,hi,hc.fresh i⟩
  · intro e he w hw
    rcases mem_union.mp (hs e he w hw) with hw|hw
    · simp only [T,mem_insert,mem_singleton] at hw ⊢
      tauto
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      exact Or.inr (Or.inr (hc.fresh i))

theorem usable_of_cfg {C : Complex V} {Q : SimpleGraph V} {Z : Finset V}
    {p : Fin 4 → V} {u v a b : V} {M : Finset (Sym2 (Fin 8))}
    (hc : Clean C Q Z {u,v,a,b} p)
    (hS : C.graph.IsNClique 3 {u,v,a}) (hR : C.graph.IsNClique 3 {u,v,b})
    (hm : M = mH1 ∨ M = mH2) (hx : IsCfg M C.graph u v a b (pack p)) :
    ∃ H, Usable C Q Z {u,v,a} {u,v,b} H := by
  obtain ⟨H,_,hH⟩ := usable_of_cfg_exact hc hS hR hm hx
  exact ⟨H,hH⟩

#print axioms usable_of_cfg

theorem permitted_hinges_exact {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ρ/4096 ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] (C : Complex V) {d η : ℝ},
        N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
        ∀ S R, C.graph.IsNClique 3 S → C.graph.IsNClique 3 R →
          (triEdges S ∩ triEdges R).card = 1 →
        ∀ (Q : SimpleGraph V) (Z : Finset V),
          (∀ w, ((Q.neighborFinset w).card : ℝ) ≤ h*C.order) →
          (Z.card : ℝ) ≤ 2*h*C.order →
          ∃ H : Finset (Sym2 V), H.card = 13 ∧ Usable C Q Z S R H := by
  obtain ⟨h,hh,hs,N,hN⟩ := private_configs hr hr'
  refine ⟨h,hh,hs,N,?_⟩
  intro V _ C d η hn hd hd' he hc S R hS hR h1 Q Z hQ hZ
  rw [← edges_agree S,← edges_agree R] at h1
  obtain ⟨u,v,a,b,huv,hua,hub,hva,hvb,hab,rfl,rfl⟩ :=
    two_triangles_sharing_edge hS.card_eq hR.card_eq h1
  have hinj : Function.Injective ![u,v,a,b] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl |
      (simp at hij; first | exact absurd hij ‹_› | exact absurd hij.symm ‹_›)
  obtain ⟨hu,ha,hv⟩ := is3Clique_triple_iff.mp hS
  obtain ⟨_,hb,hvb⟩ := is3Clique_triple_iff.mp hR
  obtain ⟨p,hp,hx⟩ := hN V C hn hd hd' he hc u v a b hinj hu ha hv hb hvb Q Z hQ hZ
  rcases hx with h₁|h₂|h₃
  · exact usable_of_cfg_exact hp hS hR (Or.inl rfl) h₁
  · exact usable_of_cfg_exact hp hS hR (Or.inr rfl) h₂
  · rw [insert_comm u v] at hp hS hR
    rw [insert_comm u v,insert_comm u v]
    exact usable_of_cfg_exact hp hS hR (Or.inr rfl) h₃

theorem permitted_hinges {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ρ/4096 ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] (C : Complex V) {d η : ℝ},
        N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
        ∀ S R, C.graph.IsNClique 3 S → C.graph.IsNClique 3 R →
          (triEdges S ∩ triEdges R).card = 1 →
        ∀ (Q : SimpleGraph V) (Z : Finset V),
          (∀ w, ((Q.neighborFinset w).card : ℝ) ≤ h*C.order) →
          (Z.card : ℝ) ≤ 2*h*C.order →
          ∃ H, Usable C Q Z S R H := by
  obtain ⟨h,hh,hs,N,hN⟩ := permitted_hinges_exact hr hr'
  refine ⟨h,hh,hs,N,?_⟩
  intro V _ C d η hn hd hd' he hc S R hS hR h1 Q Z hQ hZ
  obtain ⟨J,_,hJ⟩ := hN V C hn hd hd' he hc S R hS hR h1 Q Z hQ hZ
  exact ⟨J,hJ⟩

#print axioms Hinge.single
#print axioms permitted_hinges

omit [Fintype V] in
lemma root_diff {u v a b : V} (huv : u ≠ v) (hua : u ≠ a) (hva : v ≠ a)
    (hub : u ≠ b) (hvb : v ≠ b) (hab : a ≠ b) :
    triEdges ({u,v,a} : Finset V) \ triEdges ({u,v,b} : Finset V) = wedge u v a ∧
    triEdges ({u,v,a} : Finset V) ∩ triEdges ({u,v,b} : Finset V) = {s(u,v)} := by
  rw [triEdges_eq_insert_wedge huv hua hva,triEdges_eq_insert_wedge huv hub hvb]
  have hw := wedge_disjoint hub hvb hab
  constructor <;> ext e
  · simp only [mem_sdiff,mem_insert]
    have h₁ : e ∈ wedge u v a → e ≠ s(u,v) := fun h eq => not_mem_wedge huv hua hva (eq ▸ h)
    have h₂ : e ∈ wedge u v a → e ∉ wedge u v b := fun h => Finset.disjoint_left.mp hw h
    tauto
  · simp only [mem_inter,mem_insert,mem_singleton]
    have h₂ : e ∈ wedge u v a → e ∉ wedge u v b := fun h => Finset.disjoint_left.mp hw h
    tauto

/-- The stronger placement conclusion used by the physical slot construction. -/
theorem physical_hinges_exact {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ρ/4096 ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] (C : Complex V) {d η : ℝ},
        N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
        ∀ u v a b, a ≠ b → C.graph.IsNClique 3 {u,v,a} → C.graph.IsNClique 3 {u,v,b} →
        ∀ (B : Finset (Sym2 V)) (U : Finset V),
          (∀ w, (degIn B w : ℝ) ≤ h*C.order) →
          (U.card : ℝ)+4 ≤ 2*h*C.order →
          ∃ J, IsHinge (TypedEncoding.host C) (TypedEncoding.types C) u v a b J ∧
            Disjoint J B ∧ s(a,b) ∉ J ∧
            (∀ z ∈ U, z ∈ support J → z ∈ ({u,v,a,b} : Finset V)) ∧
            (support J).card ≤ 26 ∧ J.card = 13 := by
  obtain ⟨h,hh,hs,N,hN⟩ := permitted_hinges_exact hr hr'
  refine ⟨h,hh,hs,N,?_⟩
  intro V _ C d η hn hd hd' he hc u v a b hab hS hR B U hB hU
  let Q := SimpleGraph.fromEdgeSet (B : Set (Sym2 V))
  let _ : DecidableRel Q.Adj := fun _ _ => Classical.propDecidable _
  let Z := insert u (insert v (insert a (insert b U)))
  have hZ : (Z.card : ℝ) ≤ 2*h*C.order := by
    apply le_trans _ hU
    have hz : Z.card ≤ U.card+4 := by
      unfold Z
      have := card_insert_le u (insert v (insert a (insert b U)))
      have := card_insert_le v (insert a (insert b U))
      have := card_insert_le a (insert b U)
      have := card_insert_le b U
      omega
    exact_mod_cast hz
  have hQ (w) : ((Q.neighborFinset w).card : ℝ) ≤ h*C.order := by
    refine le_trans (Nat.cast_le.mpr ?_) (hB w)
    have hsub : Q.neighborFinset w ⊆ nbrIn B w := by
      intro y hy
      have hy' := (Q.mem_neighborFinset w y).mp hy
      rw [show Q = SimpleGraph.fromEdgeSet (B : Set (Sym2 V)) from rfl,
        SimpleGraph.fromEdgeSet_adj] at hy'
      exact mem_filter.mpr ⟨mem_univ _,hy'.1⟩
    exact (card_le_card hsub).trans (card_nbrIn_le B w)
  obtain ⟨huv,hua,hva⟩ := is3Clique_triple_iff.mp hS
  obtain ⟨_,hub,hvb⟩ := is3Clique_triple_iff.mp hR
  obtain ⟨hsd,hsi⟩ := root_diff huv.ne hua.ne hva.ne hub.ne hvb.ne hab
  have hrd := (root_diff huv.ne hub.ne hvb.ne hua.ne hva.ne hab.symm).1
  obtain ⟨J,h13,hg,hcJ,hdJ,hfree,hroots⟩ := hN V C hn hd hd' he hc _ _ hS hR
    (by rw [hsi,card_singleton]) Q Z hQ hZ
  obtain ⟨hsep,h₁,h₂⟩ := hg
  rw [hsd] at h₁
  rw [hrd] at h₂
  obtain ⟨D,hD⟩ := h₁
  have hsub : J ⊆ edges (TypedEncoding.host C) := by
    intro e he
    obtain ⟨T,hT,het⟩ := hD.exists_mem (mem_union_left _ he)
    exact triEdges_subset_edges (hD.1 T hT) het
  refine ⟨J,⟨hsub,hsep,⟨D,hD⟩,h₂⟩,?_,?_,?_,?_,h13⟩
  · apply Finset.disjoint_left.mpr
    intro e he hb
    apply Finset.disjoint_left.mp hdJ he
    have toSet (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
        e ∈ G.edgeSet → e ∈ G.edgeFinset := mem_edgeFinset.mpr
    apply toSet Q e
    unfold Q
    rw [edgeSet_fromEdgeSet,Set.mem_sdiff,Sym2.mem_diagSet]
    exact ⟨hb,C.graph.not_isDiag_of_mem_edgeSet (mem_filter.mp (hsub he)).2⟩
  · intro he
    obtain ⟨x,hx,hn⟩ := hfree _ he
    rcases Sym2.mem_iff.mp hx with rfl|rfl <;> simp [Z] at hn
  · intro z hz hm
    obtain ⟨e,he,hze⟩ := (mem_filter.mp hm).2
    have hr := hroots e he z hze
    have hz' : z ∈ Z := by simp [Z,hz]
    simp only [mem_insert,mem_singleton] at hr ⊢
    tauto
  · have hsub' : support J ⊆ J.biUnion Sym2.toFinset := by
      intro x hx
      obtain ⟨e,he,hm⟩ := (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨e,he,by simpa using hm⟩
    have hsc := card_biUnion_le_card_mul J Sym2.toFinset 2 (by
      intro e _
      induction e using Sym2.ind with
      | _ x y =>
        have he : (s(x,y)).toFinset = {x,y} := by ext; simp [Sym2.mem_iff]
        rw [he]
        exact card_le_two)
    exact (card_le_card hsub').trans (hsc.trans (Nat.mul_le_mul_right 2 hcJ))

theorem physical_hinges {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ρ/4096 ∧ ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] (C : Complex V) {d η : ℝ},
        N ≤ Fintype.card V → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
        ∀ u v a b, a ≠ b → C.graph.IsNClique 3 {u,v,a} → C.graph.IsNClique 3 {u,v,b} →
        ∀ (B : Finset (Sym2 V)) (U : Finset V),
          (∀ w, (degIn B w : ℝ) ≤ h*C.order) →
          (U.card : ℝ)+4 ≤ 2*h*C.order →
          ∃ J, IsHinge (TypedEncoding.host C) (TypedEncoding.types C) u v a b J ∧
            Disjoint J B ∧ s(a,b) ∉ J ∧
            (∀ z ∈ U, z ∈ support J → z ∈ ({u,v,a,b} : Finset V)) ∧
            (support J).card ≤ 26 := by
  obtain ⟨h,hh,hs,N,hN⟩ := physical_hinges_exact hr hr'
  refine ⟨h,hh,hs,N,?_⟩
  intro V _ C d η hn hd hd' he hc u v a b hab hS hR B U hB hU
  obtain ⟨J,hJ,hB,hdis,hU,hcJ,_⟩ := hN V C hn hd hd' he hc u v a b hab hS hR B U hB hU
  exact ⟨J,hJ,hB,hdis,hU,hcJ⟩

#print axioms physical_hinges

/- Adapted from TypedTriangle.SlotPairing, SlotGadget and SlotAbsorber.
   Copyright (c) 2026 Juan Pablo Traverso Gianini. Apache 2.0.
   Only the certificate roots may be ordinary triangles. -/
end DLP.PaperD.Below

namespace DLP.PaperD.Below.Rooted
open Finset TypedTriangle
variable {V I : Type*} [Fintype V] {σ ι : Type*}

def Root (H : Host V I) (T : Finset V) :=
  T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → H.G.Adj x y

def Apex (H : Host V I) (F : Set (Multiset I)) (α : ℝ) :=
  ∀ {a b c : V}, Root H {a,b,c} → ∀ X : Finset V,
    (X.card : ℝ) < α * Fintype.card V → ∃ x, IsAllowed H F {a,b,x} ∧ x ∉ X

def Move (H : Host V I) (F : Set (Multiset I)) (α : ℝ) (h : ℕ) :=
  6 ≤ h ∧ ∀ {u v a b : V}, a ≠ b → Root H {u,v,a} → IsAllowed H F {u,v,b} →
    ∀ (U : Finset V) (B : Finset (Sym2 V)) (d : ℕ), (∀ x, degIn B x ≤ d) →
    (U.card : ℝ) + 2 + 4 * d < α * Fintype.card V →
    ((U.card : ℝ) + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V →
    ∃ J, IsHinge H F u v a b J ∧ Disjoint J B ∧ s(a,b) ∉ J ∧
      (∀ z ∈ U, z ∈ support J → z ∈ ({u,v,a,b} : Finset V)) ∧
      (support J).card ≤ 2 * h - 3

/-- The original support estimate works for abstract hinges. For the two
models in Table 1 we can also carry the exact edge count. -/
def TrackedMove (track : Bool) (H : Host V I) (F : Set (Multiset I)) (α : ℝ) (h : ℕ) :=
  6 ≤ h ∧ ∀ {u v a b : V}, a ≠ b → Root H {u,v,a} → IsAllowed H F {u,v,b} →
    ∀ (U : Finset V) (B : Finset (Sym2 V)) (d : ℕ), (∀ x, degIn B x ≤ d) →
    (U.card : ℝ) + 2 + 4 * d < α * Fintype.card V →
    ((U.card : ℝ) + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V →
    ∃ J, IsHinge H F u v a b J ∧ Disjoint J B ∧ s(a,b) ∉ J ∧
      (∀ z ∈ U, z ∈ support J → z ∈ ({u,v,a,b} : Finset V)) ∧
      (support J).card ≤ 2 * h - 3 ∧ (track = true → J.card = 13)

lemma Move.untracked {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (hm : Move H F α h) : TrackedMove false H F α h := by
  refine ⟨hm.1,?_⟩
  intro u v a b hab ha hb U B d hd hw hw'
  obtain ⟨J,hJ,hB,hdis,hU,hcJ⟩ := hm.2 hab ha hb U B d hd hw hw'
  exact ⟨J,hJ,hB,hdis,hU,hcJ,by simp⟩

variable {track : Bool}

theorem pair_roots_tracked {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (_hα : 0 < α) (_hH3 : Apex H F α) (hH4 : TrackedMove track H F α h)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d) (P : Finset (Sym2 V))
    (base : σ → Sym2 V) (ap : σ → V) (pos : σ → Prop) (Ub : ℕ)
    (hwin1 : (Ub : ℝ) + 2 + 4 * d < α * Fintype.card V)
    (hwin2 : ((Ub : ℝ) + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∀ (N : ℕ) (Sl : Finset σ) (U : Finset V),
      (Sl.filter (fun s => ¬ pos s)).card ≤ N → U.card + N * (2 * h - 3) ≤ Ub →
      SlotFamily H F base ap Sl U P → SlotCount base pos Sl P →
      ∃ J, Basal H F (J ∪ (Sl.filter (fun s => ¬ pos s)).biUnion
          (fun s => wedgeOf (base s) (ap s))) ∧
        Basal H F (J ∪ (Sl.filter pos).biUnion (fun s => wedgeOf (base s) (ap s)) ∪ P) ∧
        Disjoint J B ∧ Fresh U J ∧ (U ∪ support J).card ≤ U.card + N * (2 * h - 3) ∧
        J.card ≤ N * (2 * h - 2).choose 2 ∧
        (track = true → J.card = 13 * (Sl.filter (fun s => ¬ pos s)).card) := by
  intro N
  induction N with
  | zero =>
    intro Sl U hN _ hS hC
    have hneg : Sl.filter (fun s => ¬ pos s) = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨∅, ?_, ?_, by simp, fun e he => by simp at he, by simp [support], by simp [hneg]⟩
    · rw [hneg]; simpa using Basal.empty H F
    · simpa using basal_pos_slots hS hC hneg
  | succ N ih =>
    intro Sl U hN hU hS hC
    by_cases hneg : Sl.filter (fun s => ¬ pos s) = ∅
    · refine ⟨∅, ?_, ?_, by simp, fun e he => by simp at he, by simp [support], by simp [hneg]⟩
      · rw [hneg]; simpa using Basal.empty H F
      · simpa using basal_pos_slots hS hC hneg
    obtain ⟨sn, hsn⟩ := Finset.nonempty_iff_ne_empty.2 hneg
    rw [Finset.mem_filter] at hsn
    -- un slot positivo con la misma base
    obtain ⟨sp, hsp⟩ : (Sl.filter (fun s => pos s ∧ base s = base sn)).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := hC (base sn)
      have h2 : 0 < (Sl.filter (fun s => ¬ pos s ∧ base s = base sn)).card :=
        Finset.card_pos.2 ⟨sn, Finset.mem_filter.2 ⟨hsn.1, hsn.2, rfl⟩⟩
      split_ifs at h1 <;> omega
    rw [Finset.mem_filter] at hsp
    obtain ⟨hspS, hspp, hspb⟩ := hsp
    have hne : sn ≠ sp := fun h' => hsn.2 (h' ▸ hspp)
    obtain ⟨u, v, he⟩ := Sym2.exists_mk_eq (base sn)
    have hTn := (hS.tri sn hsn.1).2.2
    have hTp := (hS.tri sp hspS).2.2
    rw [he, slotTri_mk] at hTn
    rw [hspb, he, slotTri_mk] at hTp
    have hab : ap sn ≠ ap sp := fun h' => hne (hS.inj sn hsn.1 sp hspS h')
    have hUb : (U.card : ℝ) ≤ Ub := by
      have : U.card ≤ Ub := by nlinarith
      exact_mod_cast this
    obtain ⟨J₀, hJ₀, hJ₀B, hJ₀ab, hJ₀U, hJ₀c, hc₀⟩ := hH4.2 hab
      ⟨hTn.1,hTn.2.1⟩ hTp U B d hdeg (by linarith)
      (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hwin2)
    set Sl' := (Sl.erase sn).erase sp
    set U' := U ∪ support J₀
    have hSl'sub : Sl' ⊆ Sl := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hsnSl' : sn ∉ Sl' := fun h' => by
      simp [Sl'] at h'
    have hspSl' : sp ∉ Sl' := fun h' => by simp [Sl'] at h'
    have hU'c : U'.card ≤ U.card + (2 * h - 3) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left hJ₀c _)
    have hS' : SlotFamily H F base ap Sl' U' P := hS.mono hSl'sub Finset.subset_union_left
    have hC' : SlotCount base pos Sl' P := by
      intro e
      have h1 := filter_erase_erase_card (Sl := Sl) (p := fun s => pos s ∧ base s = e) hne
      have h2 := filter_erase_erase_card (Sl := Sl) (p := fun s => ¬ pos s ∧ base s = e) hne
      have h3 := hC e
      by_cases hb : base sn = e
      · rw [ite_eq_right (fun h' => hsn.2 h'.2.1), ite_eq_left ⟨hspS, hspp, hspb.trans hb⟩] at h1
        rw [ite_eq_left ⟨hsn.1, hsn.2, hb⟩, ite_eq_right (fun h' => h'.2.1 hspp)] at h2
        simp only [Sl']
        split_ifs at h3 ⊢ <;> omega
      · have hb' : base sp ≠ e := hspb ▸ hb
        rw [ite_eq_right (fun h' => hb h'.2.2), ite_eq_right (fun h' => hb' h'.2.2)] at h1
        rw [ite_eq_right (fun h' => hb h'.2.2), ite_eq_right (fun h' => hb' h'.2.2)] at h2
        simp only [Sl']
        split_ifs at h3 ⊢ <;> omega
    have hN' : (Sl'.filter (fun s => ¬ pos s)).card ≤ N := by
      have h1 := filter_erase_erase_card (Sl := Sl) (p := fun s => ¬ pos s) hne
      rw [ite_eq_left ⟨hsn.1, hsn.2⟩, ite_eq_right (fun h' => h'.2 hspp)] at h1
      simp only [Sl']; omega
    have hU' : U'.card + N * (2 * h - 3) ≤ Ub := by
      have : U.card + (N + 1) * (2 * h - 3) = U.card + (2 * h - 3) + N * (2 * h - 3) := by ring
      omega
    obtain ⟨J', hJ'neg, hJ'pos, hJ'B, hJ'U, hJ'c, hJ'e, hc'⟩ := ih Sl' U' hN' hU' hS' hC'
    have hJ₀e : J₀.card ≤ (2 * h - 2).choose 2 := by
      have h6 : 6 ≤ h := hH4.1
      have := card_le_choose_of_support_le hJ₀c
      rwa [show 2 * h - 3 + 1 = 2 * h - 2 by omega] at this
    -- piezas
    have hJ₀fresh : Fresh U J₀ := hJ₀.fresh hJ₀ab U hJ₀U
    have hJ₀in : Inside U' J₀ := (inside_support J₀).mono Finset.subset_union_right
    have hWn : wedgeOf (base sn) (ap sn) = wedge u v (ap sn) := by rw [he, wedgeOf_mk]
    have hWp : wedgeOf (base sp) (ap sp) = wedge u v (ap sp) := by rw [hspb, he, wedgeOf_mk]
    have hWnin : Inside U (wedgeOf (base sn) (ap sn)) :=
      inside_wedgeOf (hS.inside sn hsn.1).1 (hS.inside sn hsn.1).2
    have hWpin : Inside U (wedgeOf (base sp) (ap sp)) :=
      inside_wedgeOf (hS.inside sp hspS).1 (hS.inside sp hspS).2
    have hnegeq : Sl.filter (fun s => ¬ pos s) = insert sn (Sl'.filter (fun s => ¬ pos s)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Sl', Finset.mem_erase]
      constructor
      · rintro ⟨hs, hps⟩
        by_cases h1 : s = sn
        · exact Or.inl h1
        · exact Or.inr ⟨⟨fun h2 => hps (h2 ▸ hspp), h1, hs⟩, hps⟩
      · rintro (rfl | ⟨⟨-, -, hs⟩, hps⟩)
        · exact ⟨hsn.1, hsn.2⟩
        · exact ⟨hs, hps⟩
    have hposeq : Sl.filter pos = insert sp (Sl'.filter pos) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Sl', Finset.mem_erase]
      constructor
      · rintro ⟨hs, hps⟩
        by_cases h1 : s = sp
        · exact Or.inl h1
        · exact Or.inr ⟨⟨h1, fun h2 => hsn.2 (h2 ▸ hps), hs⟩, hps⟩
      · rintro (rfl | ⟨⟨-, -, hs⟩, hps⟩)
        · exact ⟨hspS, hspp⟩
        · exact ⟨hs, hps⟩
    have hnegsub : Sl'.filter (fun s => ¬ pos s) ⊆ Sl := (Finset.filter_subset _ _).trans hSl'sub
    have hpossub : Sl'.filter pos ⊆ Sl := (Finset.filter_subset _ _).trans hSl'sub
    refine ⟨J₀ ∪ J', ?_, ?_, Finset.disjoint_union_left.2 ⟨hJ₀B, hJ'B⟩,
      hJ₀fresh.union (hJ'U.anti Finset.subset_union_left), ?_, ?_, ?_⟩
    · rw [hnegeq, Finset.biUnion_insert]
      have heq : J₀ ∪ J' ∪ (wedgeOf (base sn) (ap sn) ∪
          (Sl'.filter (fun s => ¬ pos s)).biUnion (fun s => wedgeOf (base s) (ap s))) =
          (J₀ ∪ wedgeOf (base sn) (ap sn)) ∪
          (J' ∪ (Sl'.filter (fun s => ¬ pos s)).biUnion (fun s => wedgeOf (base s) (ap s))) := by
        ext; simp only [Finset.mem_union]; tauto
      rw [heq]
      refine Basal.union (by rw [hWn]; exact hJ₀.2.2.1) hJ'neg ?_
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, ?_⟩,
        Finset.disjoint_union_right.2 ⟨?_, ?_⟩⟩
      · exact hJ₀in.disjoint_fresh hJ'U
      · exact ((hS.inside_wedges _ hnegsub).disjoint_fresh hJ₀fresh).symm
      · exact (hWnin.mono Finset.subset_union_left).disjoint_fresh hJ'U
      · exact hS.wedge_disjoint_biUnion hsn.1 _ hnegsub (fun h' => hsnSl'
          (Finset.mem_filter.1 h').1)
    · rw [hposeq, Finset.biUnion_insert]
      have heq : J₀ ∪ J' ∪ (wedgeOf (base sp) (ap sp) ∪
          (Sl'.filter pos).biUnion (fun s => wedgeOf (base s) (ap s))) ∪ P =
          (J₀ ∪ wedgeOf (base sp) (ap sp)) ∪
          (J' ∪ (Sl'.filter pos).biUnion (fun s => wedgeOf (base s) (ap s)) ∪ P) := by
        ext; simp only [Finset.mem_union]; tauto
      rw [heq]
      refine Basal.union (by rw [hWp]; exact hJ₀.2.2.2) hJ'pos ?_
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2
        ⟨Finset.disjoint_union_right.2 ⟨?_, ?_⟩, ?_⟩, Finset.disjoint_union_right.2
        ⟨Finset.disjoint_union_right.2 ⟨?_, ?_⟩, ?_⟩⟩
      · exact hJ₀in.disjoint_fresh hJ'U
      · exact ((hS.inside_wedges _ hpossub).disjoint_fresh hJ₀fresh).symm
      · exact (hS.insideP.disjoint_fresh hJ₀fresh).symm
      · exact (hWpin.mono Finset.subset_union_left).disjoint_fresh hJ'U
      · exact hS.wedge_disjoint_biUnion hspS _ hpossub (fun h' => hspSl'
          (Finset.mem_filter.1 h').1)
      · rw [Finset.disjoint_right]
        intro f hf
        exact not_mem_wedgeOf_of_not_mem (hS.apexP f hf sp hspS)
    · have heq : U ∪ support (J₀ ∪ J') = U' ∪ support J' := by
        rw [support_union]; simp only [U', Finset.union_assoc]
      rw [heq]
      have : U.card + (N + 1) * (2 * h - 3) = U.card + (2 * h - 3) + N * (2 * h - 3) := by ring
      omega
    · refine (Finset.card_union_le _ _).trans ?_
      rw [Nat.succ_mul]
      omega
    · intro ht
      rw [Finset.card_union_of_disjoint (hJ₀in.disjoint_fresh hJ'U), hc₀ ht, hc' ht,
        hnegeq, Finset.card_insert_of_notMem (fun hs => hsnSl' (Finset.mem_filter.mp hs).1)]
      omega

theorem pair_roots {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (_hα : 0 < α) (_hH3 : Apex H F α) (hH4 : Move H F α h)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d) (P : Finset (Sym2 V))
    (base : σ → Sym2 V) (ap : σ → V) (pos : σ → Prop) (Ub : ℕ)
    (hwin1 : (Ub : ℝ) + 2 + 4 * d < α * Fintype.card V)
    (hwin2 : ((Ub : ℝ) + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∀ (N : ℕ) (Sl : Finset σ) (U : Finset V),
      (Sl.filter (fun s => ¬ pos s)).card ≤ N → U.card + N * (2 * h - 3) ≤ Ub →
      SlotFamily H F base ap Sl U P → SlotCount base pos Sl P →
      ∃ J, Basal H F (J ∪ (Sl.filter (fun s => ¬ pos s)).biUnion
          (fun s => wedgeOf (base s) (ap s))) ∧
        Basal H F (J ∪ (Sl.filter pos).biUnion (fun s => wedgeOf (base s) (ap s)) ∪ P) ∧
        Disjoint J B ∧ Fresh U J ∧ (U ∪ support J).card ≤ U.card + N * (2 * h - 3) ∧
        J.card ≤ N * (2 * h - 2).choose 2 := by
  intro N Sl U hc hu hs he
  obtain ⟨J,h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := pair_roots_tracked _hα _hH3 hH4.untracked
    B d hdeg P base ap pos Ub hwin1 hwin2 N Sl U hc hu hs he
  exact ⟨J,h₁,h₂,h₃,h₄,h₅,h₆⟩

omit [Fintype V] in
private lemma two_edges {a b : V} (x : V) (hab : a ≠ b) : (wedge a b x).card = 2 := by
  apply Finset.card_pair
  intro he
  rcases Sym2.eq_iff.mp he with h|h
  · exact hab h.1
  · exact hab (h.1.trans h.2)



theorem root_core_tracked {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (_hα : 0 < α) (hH3 : Apex H F α) (hH4 : TrackedMove track H F α h) {a b c : V}
    (hT : Root H {a, b, c}) (U : Finset V) (haU : a ∈ U) (hbU : b ∈ U) (hcU : c ∈ U)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d)
    (hwin1 : (U.card : ℝ) + 3 + 4 * d < α * Fintype.card V)
    (hwin2 : ((U.card : ℝ) + 1 + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∃ (Y : Finset (Sym2 V)) (x y z : V),
      IsAllowed H F {a, b, x} ∧ IsAllowed H F {a, c, y} ∧ IsAllowed H F {b, c, z} ∧
      x ∉ U ∧ y ∉ U ∧ z ∉ U ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Basal H F Y ∧ Basal H F (Y ∪ (wedge a b x ∪ wedge a c y ∪ wedge b c z)) ∧
      Disjoint Y (wedge a b x ∪ wedge a c y ∪ wedge b c z) ∧
      Disjoint (Y ∪ (wedge a b x ∪ wedge a c y ∪ wedge b c z)) B ∧ Fresh U Y ∧
      (U ∪ support (Y ∪ (wedge a b x ∪ wedge a c y ∪ wedge b c z))).card ≤
        U.card + (2 * h - 2) ∧ Y.card ≤ (2 * h - 2).choose 2 ∧
        (track = true → Y.card = 9) := by
  obtain ⟨hab, hac, hbc⟩ := distinct_of_card_three hT.1
  -- ápice `x` de `ab`
  set X := U ∪ nbrIn B a ∪ nbrIn B b
  have hXc : (X.card : ℝ) < α * Fintype.card V := by
    have h1 : X.card ≤ U.card + 2 * d := by
      have := fun w => (card_nbrIn_le B w).trans (hdeg w)
      have h2 := (Finset.card_union_le (U ∪ nbrIn B a) (nbrIn B b)).trans
        (Nat.add_le_add_right (Finset.card_union_le U (nbrIn B a)) _)
      linarith [this a, this b]
    have : (X.card : ℝ) ≤ U.card + 2 * d := by exact_mod_cast h1
    linarith
  obtain ⟨x, hTx, hxX⟩ := hH3 hT X hXc
  simp only [X, Finset.mem_union, not_or, nbrIn, Finset.mem_filter, Finset.mem_univ,
    true_and] at hxX
  obtain ⟨⟨hxU, hxBa⟩, hxBb⟩ := hxX
  have hcx : c ≠ x := fun h' => hxU (h' ▸ hcU)
  have hax : a ≠ x := fun h' => hxU (h' ▸ haU)
  have hbx : b ≠ x := fun h' => hxU (h' ▸ hbU)
  -- bisagra compuesta robusta entre `abc` y `abx`
  have hcardx : ((insert x U).card : ℝ) ≤ U.card + 1 := by
    exact_mod_cast Finset.card_insert_le x U
  obtain ⟨J, hJ, hJB, hJcx, hJU, hJc, hc13⟩ := hH4.2 hcx hT hTx
    (insert x U) B d hdeg (by linarith)
    (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hwin2)
  obtain ⟨hJsub, hJdisj, ⟨Dc, hDc⟩, ⟨Dx, hDx⟩⟩ := hJ
  have notJ : ∀ f, f ∈ triEdges ({a, b, c} : Finset V) ∪ triEdges ({a, b, x} : Finset V) →
      f ∉ J := fun f hf hfJ => Finset.disjoint_left.1 hJdisj hfJ hf
  have habJ : s(a, b) ∉ J := notJ _ (Finset.mem_union_left _ (mem_triEdges.2 ⟨by simp, by simp, hab⟩))
  have hacJ : s(a, c) ∉ J := notJ _ (Finset.mem_union_left _ (mem_triEdges.2 ⟨by simp, by simp, hac⟩))
  have hbcJ : s(b, c) ∉ J := notJ _ (Finset.mem_union_left _ (mem_triEdges.2 ⟨by simp, by simp, hbc⟩))
  have haxJ : s(a, x) ∉ J := notJ _ (Finset.mem_union_right _ (mem_triEdges.2 ⟨by simp, by simp, hax⟩))
  have hbxJ : s(b, x) ∉ J := notJ _ (Finset.mem_union_right _ (mem_triEdges.2 ⟨by simp, by simp, hbx⟩))
  have hfreshJ : Fresh (insert x U) J := (show IsHinge H F a b c x J from
    ⟨hJsub, hJdisj, ⟨Dc, hDc⟩, ⟨Dx, hDx⟩⟩).fresh hJcx (insert x U) hJU
  have hsuppJ : ∀ w, w ∈ support J → w ∉ ({a, b, c, x} : Finset V) → w ∉ U := by
    intro w hw hwR hwU
    exact hwR (hJU w (Finset.mem_insert_of_mem hwU) hw)
  -- triángulo `acy` de `D^c`
  obtain ⟨T1, hT1, y, haT1, hcT1, hyT1, hya, hyc, hay, hcy⟩ :=
    hDc.third (p := a) (q := c) (by simp [wedge])
  obtain ⟨T2, hT2, z, hbT2, hcT2, hzT2, hzb, hzc, hbz, hcz⟩ :=
    hDc.third (p := b) (q := c) (by simp [wedge])
  have hayJ : s(a, y) ∈ J := by
    simp only [Finset.mem_union, wedge, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff] at hay
    rcases hay with h' | (⟨-, h'⟩ | ⟨h', -⟩) | (⟨h', -⟩ | ⟨h', -⟩)
    · exact h'
    · exact absurd h' hyc
    · exact absurd h' hac
    · exact absurd h' hab
    · exact absurd h' hac
  have hyb : y ≠ b := fun h' => habJ (h' ▸ hayJ)
  have hcyJ : s(c, y) ∈ J := by
    simp only [Finset.mem_union, wedge, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff] at hcy
    rcases hcy with h' | (⟨h', -⟩ | ⟨-, h'⟩) | (⟨h', -⟩ | ⟨-, h'⟩)
    · exact h'
    · exact absurd h'.symm hac
    · exact absurd h' hya
    · exact absurd h'.symm hbc
    · exact absurd h' hyb
  have hyx : y ≠ x := fun h' => haxJ (h' ▸ hayJ)
  have hbzJ : s(b, z) ∈ J := by
    simp only [Finset.mem_union, wedge, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff] at hbz
    rcases hbz with h' | (⟨h', -⟩ | ⟨h', -⟩) | (⟨-, h'⟩ | ⟨h', -⟩)
    · exact h'
    · exact absurd h'.symm hab
    · exact absurd h' hbc
    · exact absurd h' hzc
    · exact absurd h' hbc
  have hza : z ≠ a := fun h' => habJ (by rw [Sym2.eq_swap]; exact h' ▸ hbzJ)
  have hczJ : s(c, z) ∈ J := by
    simp only [Finset.mem_union, wedge, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff] at hcz
    rcases hcz with h' | (⟨h', -⟩ | ⟨-, h'⟩) | (⟨h', -⟩ | ⟨-, h'⟩)
    · exact h'
    · exact absurd h'.symm hac
    · exact absurd h' hza
    · exact absurd h'.symm hbc
    · exact absurd h' hzb
  have hzx : z ≠ x := fun h' => hbxJ (h' ▸ hbzJ)
  have hyU : y ∉ U := hsuppJ y (mem_support_of_mem hayJ (by simp)) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hya, hyb, hyc, hyx⟩)
  have hzU : z ∉ U := hsuppJ z (mem_support_of_mem hbzJ (by simp)) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hza, hzb, hzc, hzx⟩)
  have hT1eq : T1 = {a, c, y} := eq_three_of_mem (hDc.1 T1 hT1).1 haT1 hcT1 hyT1 hac
    (Ne.symm hya) (Ne.symm hyc)
  have hT2eq : T2 = {b, c, z} := eq_three_of_mem (hDc.1 T2 hT2).1 hbT2 hcT2 hzT2 hbc
    (Ne.symm hzb) (Ne.symm hzc)
  have hyz : y ≠ z := by
    intro hyz
    have hne : T1 ≠ T2 := by
      intro h'
      rw [h', hT2eq] at haT1
      simp only [Finset.mem_insert, Finset.mem_singleton] at haT1
      rcases haT1 with h'' | h'' | h''
      exacts [hab h'', hac h'', hza h''.symm]
    exact hne (hDc.unique hT1 hT2 (by rw [hT1eq]; exact mem_triEdges.2 ⟨by simp, by simp, Ne.symm hyc⟩)
      (by rw [hT2eq, ← hyz]; exact mem_triEdges.2 ⟨by simp, by simp [hyz], Ne.symm hyc⟩))
  have hTacy : IsAllowed H F {a, c, y} := hT1eq ▸ hDc.1 T1 hT1
  have hTbcz : IsAllowed H F {b, c, z} := hT2eq ▸ hDc.1 T2 hT2
  -- el gadget
  set Wab := wedge a b x
  set Wac := wedge a c y
  set Wbc := wedge b c z
  have hWacJ : Wac ⊆ J := by
    intro f hf; simp only [Wac, wedge, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact hayJ
    · exact hcyJ
  have hWbcJ : Wbc ⊆ J := by
    intro f hf; simp only [Wbc, wedge, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact hbzJ
    · exact hczJ
  have hWabJ : Disjoint J Wab := by
    simp only [Wab, wedge, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact ⟨haxJ, hbxJ⟩
  set Y := J \ (Wac ∪ Wbc) with hYdef
  have hYsub : Y ⊆ J := Finset.sdiff_subset
  have hall : Y ∪ (Wab ∪ Wac ∪ Wbc) = J ∪ Wab := by
    ext f; simp only [Y, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hf, -⟩ | (hf | hf) | hf)
      · exact Or.inl hf
      · exact Or.inr hf
      · exact Or.inl (hWacJ hf)
      · exact Or.inl (hWbcJ hf)
    · rintro (hf | hf)
      · by_cases h1 : f ∈ Wac ∪ Wbc
        · rcases Finset.mem_union.1 h1 with h2 | h2
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨hf, by simpa using h1⟩
      · exact Or.inr (Or.inl (Or.inl hf))
  have hYbasal : Basal H F Y := by
    have hsub : ({T1, T2} : Finset (Finset V)) ⊆ Dc := by
      intro T hT; simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl <;> assumption
    refine Basal.congr ⟨_, hDc.sdiff_sub hsub⟩ ?_
    rw [Finset.biUnion_insert, Finset.singleton_biUnion, hT1eq, hT2eq,
      triEdges_eq_insert_wedge hac (Ne.symm hya) (Ne.symm hyc),
      triEdges_eq_insert_wedge hbc (Ne.symm hzb) (Ne.symm hzc),
      show wedge a b c = {s(a, c), s(b, c)} from rfl,
      show wedge a c y = Wac from rfl, show wedge b c z = Wbc from rfl]
    ext f
    have h1 : f ∈ J → f ≠ s(a, c) := fun hf he => hacJ (he ▸ hf)
    have h2 : f ∈ J → f ≠ s(b, c) := fun hf he => hbcJ (he ▸ hf)
    simp only [Y, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hf | hf | hf, hn⟩
      · exact ⟨hf, fun h => hn (h.elim (fun h => Or.inl (Or.inr h)) (fun h => Or.inr (Or.inr h)))⟩
      · exact absurd (Or.inl (Or.inl hf)) hn
      · exact absurd (Or.inr (Or.inl hf)) hn
    · rintro ⟨hf, hn⟩
      refine ⟨Or.inl hf, ?_⟩
      rintro ((h | h) | h | h)
      · exact h1 hf h
      · exact hn (Or.inl h)
      · exact h2 hf h
      · exact hn (Or.inr h)
  have h6 : 6 ≤ h := hH4.1
  refine ⟨Y, x, y, z, hTx, hTacy, hTbcz, hxU, hyU, hzU, Ne.symm hyx, Ne.symm hzx, hyz, hYbasal,
    ?_, ?_, ?_, (hfreshJ.subset hYsub).anti (Finset.subset_insert x U), ?_, ?_, ?_⟩
  · rw [hall]; exact ⟨Dx, hDx⟩
  · refine Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
      ⟨Disjoint.mono_left hYsub hWabJ, ?_⟩, ?_⟩
    · exact Disjoint.mono_right Finset.subset_union_left Finset.sdiff_disjoint
    · exact Disjoint.mono_right Finset.subset_union_right Finset.sdiff_disjoint
  · rw [hall]
    refine Finset.disjoint_union_left.2 ⟨hJB, ?_⟩
    simp only [Wab, wedge, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hxBa, hxBb⟩
  · rw [hall, support_union, show Wab = wedge a b x from rfl, support_wedge]
    have hsub : U ∪ (support J ∪ {a, b, x}) ⊆ insert x (U ∪ support J) := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with hw | hw | hw | hw | hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr hw)
      · exact Or.inr (Or.inl (hw ▸ haU))
      · exact Or.inr (Or.inl (hw ▸ hbU))
      · exact Or.inl hw
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    have := Finset.card_union_le U (support J)
    omega
  · have := card_le_choose_of_support_le hJc
    rw [show 2 * h - 3 + 1 = 2 * h - 2 by omega] at this
    exact (Finset.card_le_card hYsub).trans this
  · intro ht
    have hd : Disjoint Wac Wbc := by
      rw [show Wac = wedgeOf s(a,c) y from (wedgeOf_mk a c y).symm,
        show Wbc = wedgeOf s(b,c) z from (wedgeOf_mk b c z).symm]
      exact wedgeOf_disjoint hyz (by simp [Sym2.mem_iff, hza, hzc])
    rw [hYdef, Finset.card_sdiff_of_subset (Finset.union_subset hWacJ hWbcJ),
      Finset.card_union_of_disjoint hd, hc13 ht, show Wac.card = 2 from two_edges y hac, show Wbc.card = 2 from two_edges z hbc]

theorem root_core {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (_hα : 0 < α) (hH3 : Apex H F α) (hH4 : Move H F α h) {a b c : V}
    (hT : Root H {a, b, c}) (U : Finset V) (haU : a ∈ U) (hbU : b ∈ U) (hcU : c ∈ U)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d)
    (hwin1 : (U.card : ℝ) + 3 + 4 * d < α * Fintype.card V)
    (hwin2 : ((U.card : ℝ) + 1 + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∃ (Y : Finset (Sym2 V)) (x y z : V),
      IsAllowed H F {a, b, x} ∧ IsAllowed H F {a, c, y} ∧ IsAllowed H F {b, c, z} ∧
      x ∉ U ∧ y ∉ U ∧ z ∉ U ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      Basal H F Y ∧ Basal H F (Y ∪ (wedge a b x ∪ wedge a c y ∪ wedge b c z)) ∧
      Disjoint Y (wedge a b x ∪ wedge a c y ∪ wedge b c z) ∧
      Disjoint (Y ∪ (wedge a b x ∪ wedge a c y ∪ wedge b c z)) B ∧ Fresh U Y ∧
      (U ∪ support (Y ∪ (wedge a b x ∪ wedge a c y ∪ wedge b c z))).card ≤
        U.card + (2 * h - 2) ∧ Y.card ≤ (2 * h - 2).choose 2 := by
  obtain ⟨Y,x,y,z,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,_⟩ :=
    root_core_tracked _hα hH3 hH4.untracked hT U haU hbU hcU B d hdeg hwin1 hwin2
  exact ⟨Y,x,y,z,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩


/-- **Gadget de aparición (forma uniforme por slots).** Para una aparición de un triángulo
permitido `T ⊆ U`, existen `Y` y ápices `ap e` (para `e ∈ E(T)`), frescos fuera de `U` y
distintos, tales que cada `e ∪ W_e` es un triángulo permitido, `Y` y `Y ∪ ⋃ W_e` son
basales, y el gadget evita `B` y no tiene aristas dentro de `U`. -/
theorem root_gadget_tracked {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (hα : 0 < α) (hH3 : Apex H F α) (hH4 : TrackedMove track H F α h) {T : Finset V}
    (hT : Root H T) (U : Finset V) (hTU : T ⊆ U)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d)
    (hwin1 : (U.card : ℝ) + 3 + 4 * d < α * Fintype.card V)
    (hwin2 : ((U.card : ℝ) + 1 + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∃ (Y : Finset (Sym2 V)) (ap : Sym2 V → V),
      (∀ e ∈ triEdges T, ap e ∉ U ∧ ap e ∉ e ∧ IsAllowed H F (slotTri e (ap e))) ∧
      (∀ e ∈ triEdges T, ∀ e' ∈ triEdges T, ap e = ap e' → e = e') ∧
      Basal H F Y ∧ Basal H F (Y ∪ (triEdges T).biUnion (fun e => wedgeOf e (ap e))) ∧
      Disjoint Y ((triEdges T).biUnion (fun e => wedgeOf e (ap e))) ∧
      Disjoint (Y ∪ (triEdges T).biUnion (fun e => wedgeOf e (ap e))) B ∧ Fresh U Y ∧
      (U ∪ support (Y ∪ (triEdges T).biUnion (fun e => wedgeOf e (ap e)))).card ≤
        U.card + (2 * h - 2) ∧ Y.card ≤ (2 * h - 2).choose 2 ∧
        (track = true → Y.card = 9) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT.1
  have haU : a ∈ U := hTU (by simp)
  have hbU : b ∈ U := hTU (by simp)
  have hcU : c ∈ U := hTU (by simp)
  obtain ⟨Y, x, y, z, hTx, hTy, hTz, hxU, hyU, hzU, hxy, hxz, hyz, hY, hYW, hYWd, hYB, hYU,
    hcard, hYe⟩ := root_core_tracked hα hH3 hH4 hT U haU hbU hcU B d hdeg hwin1 hwin2
  set ap : Sym2 V → V := fun e => if e = s(a, b) then x else if e = s(a, c) then y else z
  have h1 : s(a, c) ≠ s(a, b) := by
    intro h'; rw [Sym2.eq_iff] at h'; rcases h' with ⟨-, h'⟩ | ⟨h', -⟩
    exacts [hbc h'.symm, hab h']
  have h2 : s(b, c) ≠ s(a, b) := by
    intro h'; rw [Sym2.eq_iff] at h'; rcases h' with ⟨h', -⟩ | ⟨-, h'⟩
    exacts [hab h'.symm, hac h'.symm]
  have h3 : s(b, c) ≠ s(a, c) := by
    intro h'; rw [Sym2.eq_iff] at h'; rcases h' with ⟨h', -⟩ | ⟨h', -⟩
    exacts [hab h'.symm, hbc h']
  have hapab : ap s(a, b) = x := by simp [ap]
  have hapac : ap s(a, c) = y := by simp [ap, h1]
  have hapbc : ap s(b, c) = z := by simp [ap, h2, h3]
  have hE := triEdges_three hab hac hbc
  have hW : (triEdges ({a, b, c} : Finset V)).biUnion (fun e => wedgeOf e (ap e)) =
      wedge a b x ∪ wedge a c y ∪ wedge b c z := by
    rw [hE, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, hapab, hapac,
      hapbc, wedgeOf_mk, wedgeOf_mk, wedgeOf_mk, Finset.union_assoc]
  refine ⟨Y, ap, ?_, ?_, hY, by rw [hW]; exact hYW, by rw [hW]; exact hYWd,
    by rw [hW]; exact hYB, hYU, by rw [hW]; exact hcard, hYe⟩
  · intro e he
    rw [hE] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [hapab, slotTri_mk]
      exact ⟨hxU, by simp only [Sym2.mem_iff, not_or]; exact ⟨fun h' => hxU (h' ▸ haU),
        fun h' => hxU (h' ▸ hbU)⟩, hTx⟩
    · rw [hapac, slotTri_mk]
      exact ⟨hyU, by simp only [Sym2.mem_iff, not_or]; exact ⟨fun h' => hyU (h' ▸ haU),
        fun h' => hyU (h' ▸ hcU)⟩, hTy⟩
    · rw [hapbc, slotTri_mk]
      exact ⟨hzU, by simp only [Sym2.mem_iff, not_or]; exact ⟨fun h' => hzU (h' ▸ hbU),
        fun h' => hzU (h' ▸ hcU)⟩, hTz⟩
  · intro e he e' he' hee
    rw [hE] at he he'
    simp only [Finset.mem_insert, Finset.mem_singleton] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;>
      simp only [hapab, hapac, hapbc] at hee <;> first | rfl | exact absurd hee ‹_› |
        exact absurd hee.symm ‹_›

theorem root_gadget {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (hα : 0 < α) (hH3 : Apex H F α) (hH4 : Move H F α h) {T : Finset V}
    (hT : Root H T) (U : Finset V) (hTU : T ⊆ U)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d)
    (hwin1 : (U.card : ℝ) + 3 + 4 * d < α * Fintype.card V)
    (hwin2 : ((U.card : ℝ) + 1 + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∃ (Y : Finset (Sym2 V)) (ap : Sym2 V → V),
      (∀ e ∈ triEdges T, ap e ∉ U ∧ ap e ∉ e ∧ IsAllowed H F (slotTri e (ap e))) ∧
      (∀ e ∈ triEdges T, ∀ e' ∈ triEdges T, ap e = ap e' → e = e') ∧
      Basal H F Y ∧ Basal H F (Y ∪ (triEdges T).biUnion (fun e => wedgeOf e (ap e))) ∧
      Disjoint Y ((triEdges T).biUnion (fun e => wedgeOf e (ap e))) ∧
      Disjoint (Y ∪ (triEdges T).biUnion (fun e => wedgeOf e (ap e))) B ∧ Fresh U Y ∧
      (U ∪ support (Y ∪ (triEdges T).biUnion (fun e => wedgeOf e (ap e)))).card ≤
        U.card + (2 * h - 2) ∧ Y.card ≤ (2 * h - 2).choose 2 := by
  obtain ⟨Y,ap,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,_⟩ :=
    root_gadget_tracked hα hH3 hH4.untracked hT U hTU B d hdeg hwin1 hwin2
  exact ⟨Y,ap,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩


theorem place_roots_tracked {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (hα : 0 < α) (hH3 : Apex H F α) (hH4 : TrackedMove track H F α h)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d)
    (tri : ι → Finset V) (sgn : ι → Prop) (Ub : ℕ)
    (hwin1 : (Ub : ℝ) + 3 + 4 * d < α * Fintype.card V)
    (hwin2 : ((Ub : ℝ) + 1 + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∀ (O : Finset ι) (U : Finset V), (∀ o ∈ O, Root H (tri o) ∧ tri o ⊆ U) →
      U.card + O.card * (2 * h - 2) ≤ Ub →
      ∃ (Y : Finset (Sym2 V)) (ap : ι × Sym2 V → V) (U' : Finset V),
        U ⊆ U' ∧ U'.card ≤ U.card + O.card * (2 * h - 2) ∧
        (∀ s ∈ occSlots O tri, ap s ∉ U ∧ ap s ∈ U' ∧ ap s ∉ s.2 ∧
          IsAllowed H F (slotTri s.2 (ap s))) ∧
        (∀ s ∈ occSlots O tri, ∀ s' ∈ occSlots O tri, ap s = ap s' → s = s') ∧
        Basal H F (Y ∪ ((occSlots O tri).filter (fun s => sgn s.1)).biUnion
          (fun s => wedgeOf s.2 (ap s))) ∧
        Basal H F (Y ∪ ((occSlots O tri).filter (fun s => ¬ sgn s.1)).biUnion
          (fun s => wedgeOf s.2 (ap s))) ∧
        Disjoint Y ((occSlots O tri).biUnion (fun s => wedgeOf s.2 (ap s))) ∧
        Disjoint (Y ∪ (occSlots O tri).biUnion (fun s => wedgeOf s.2 (ap s))) B ∧
        Fresh U Y ∧ Inside U' Y ∧ Y.card ≤ O.card * (2 * h - 2).choose 2 ∧
        (track = true → Y.card = 9 * O.card) := by
  intro O
  induction O using Finset.induction_on with
  | empty =>
    intro U _ _
    refine ⟨∅, fun s => (Quot.out s.2).1, U, subset_refl _, by simp, by simp [occSlots],
      by simp [occSlots], ?_, ?_, by simp, by simp [occSlots], fun e he => by simp at he,
      fun e he => by simp at he, by simp⟩
    · simpa [occSlots] using Basal.empty H F
    · simpa [occSlots] using Basal.empty H F
  | @insert o O ho ih =>
    intro U hOU hU
    have hoU := hOU o (Finset.mem_insert_self _ _)
    have hcardins : (insert o O).card = O.card + 1 := Finset.card_insert_of_notMem ho
    have hUb : (U.card : ℝ) ≤ Ub := by
      have : U.card ≤ Ub := by rw [hcardins] at hU; nlinarith
      exact_mod_cast this
    obtain ⟨Y₀, ap₀, hap₀, hinj₀, hY₀, hY₀W, hY₀Wd, hY₀B, hY₀U, hcard₀, hY₀e,h₀nine⟩ :=
      root_gadget_tracked hα hH3 hH4 hoU.1 U hoU.2 B d hdeg (by linarith)
        (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hwin2)
    set W₀ := (triEdges (tri o)).biUnion (fun e => wedgeOf e (ap₀ e))
    set U₁ := U ∪ support (Y₀ ∪ W₀)
    have hUU₁ : U ⊆ U₁ := Finset.subset_union_left
    have hin₁ : Inside U₁ (Y₀ ∪ W₀) := (inside_support _).mono Finset.subset_union_right
    obtain ⟨Y', ap', U', hU₁U', hU'c, hap', hinj', hY'pos, hY'neg, hY'Wd, hY'B, hY'U, hY'in,
      hY'e,hnine⟩ :=
      ih U₁ (fun o' ho' => ⟨(hOU o' (Finset.mem_insert_of_mem ho')).1,
        (hOU o' (Finset.mem_insert_of_mem ho')).2.trans hUU₁⟩) (by
          rw [hcardins] at hU
          have : (O.card + 1) * (2 * h - 2) = O.card * (2 * h - 2) + (2 * h - 2) := by ring
          have h0 : (U ∪ support (Y₀ ∪ W₀)).card ≤ U.card + (2 * h - 2) := hcard₀
          omega)
    set ap : ι × Sym2 V → V := fun s => if s.1 = o then ap₀ s.2 else ap' s
    have hap_o : ∀ e, ap (o, e) = ap₀ e := fun e => by simp [ap]
    have hap_O : ∀ s ∈ occSlots O tri, ap s = ap' s := fun s hs => by
      have : s.1 ≠ o := fun h' => ho (h' ▸ (mem_occSlots.1 hs).1)
      simp [ap, this]
    have hap₀U₁ : ∀ e ∈ triEdges (tri o), ap₀ e ∈ U₁ := fun e he =>
      Finset.mem_union_right _ (apex_mem_support (not_isDiag_of_mem_triEdges he)
        (fun f hf => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, hf⟩)))
    have hW'eq : ∀ (q : ι × Sym2 V → Prop) [DecidablePred q],
        ((occSlots O tri).filter q).biUnion (fun s => wedgeOf s.2 (ap s)) =
        ((occSlots O tri).filter q).biUnion (fun s => wedgeOf s.2 (ap' s)) := fun q _ =>
      Finset.biUnion_congr rfl (fun s hs => by rw [hap_O s (Finset.mem_filter.1 hs).1])
    have hW₀eq : (triEdges (tri o)).biUnion (fun e => wedgeOf (o, e).2 (ap (o, e))) = W₀ :=
      Finset.biUnion_congr rfl (fun e _ => by rw [hap_o])
    have hfresh' : ∀ (q : ι × Sym2 V → Prop) [DecidablePred q],
        Fresh U₁ (((occSlots O tri).filter q).biUnion (fun s => wedgeOf s.2 (ap' s))) :=
      fun q _ => fresh_wedges (fun s hs => (hap' s (Finset.mem_filter.1 hs).1).1)
    have hsplit : ∀ (q : ι → Prop) [DecidablePred q],
        ((occSlots (insert o O) tri).filter (fun s => q s.1)).biUnion
          (fun s => wedgeOf s.2 (ap s)) = (if q o then W₀ else ∅) ∪
        ((occSlots O tri).filter (fun s => q s.1)).biUnion (fun s => wedgeOf s.2 (ap' s)) := by
      intro q _
      rw [biUnion_filter_insert, hW'eq (fun s => q s.1)]
      congr 1
      split_ifs
      · exact hW₀eq
      · rfl
    have hWall : (occSlots (insert o O) tri).biUnion (fun s => wedgeOf s.2 (ap s)) =
        W₀ ∪ (occSlots O tri).biUnion (fun s => wedgeOf s.2 (ap' s)) := by
      have := hsplit (fun _ => True)
      simp only [ite_true, Finset.filter_true] at this
      exact this
    have hY'U₁ : Fresh U₁ Y' := hY'U
    have hfreshall : Fresh U₁ ((occSlots O tri).biUnion (fun s => wedgeOf s.2 (ap' s))) :=
      fresh_wedges (fun s hs => (hap' s hs).1)
    have hdisj₁ : ∀ X, Fresh U₁ X → Disjoint (Y₀ ∪ W₀) X := fun X hX => hin₁.disjoint_fresh hX
    have hmode : ∀ (q : ι → Prop) [DecidablePred q],
        Basal H F (Y' ∪ ((occSlots O tri).filter (fun s => q s.1)).biUnion
          (fun s => wedgeOf s.2 (ap' s))) →
        Basal H F ((Y₀ ∪ Y') ∪ ((occSlots (insert o O) tri).filter (fun s => q s.1)).biUnion
          (fun s => wedgeOf s.2 (ap s))) := by
      intro q _ hq
      rw [hsplit q]
      set X0 : Finset (Sym2 V) := if q o then W₀ else ∅ with hX0
      set R := ((occSlots O tri).filter (fun s => q s.1)).biUnion (fun s => wedgeOf s.2 (ap' s))
      have heq : Y₀ ∪ Y' ∪ (X0 ∪ R) = (Y₀ ∪ X0) ∪ (Y' ∪ R) := by
        ext; simp only [Finset.mem_union]; tauto
      have hX0sub : Y₀ ∪ X0 ⊆ Y₀ ∪ W₀ := by
        intro f hf
        rw [hX0] at hf
        split_ifs at hf
        · exact hf
        · exact Finset.mem_union_left _ (by simpa using hf)
      have hq0 : Basal H F (Y₀ ∪ X0) := by
        rw [hX0]; split_ifs
        · exact hY₀W
        · simpa using hY₀
      rw [heq]
      exact Basal.union hq0 hq (Disjoint.mono_left hX0sub (hdisj₁ _ (hY'U₁.union (hfresh' (fun s => q s.1)))))
    have hcardU₁ : U₁.card ≤ U.card + (2 * h - 2) := hcard₀
    refine ⟨Y₀ ∪ Y', ap, U', hUU₁.trans hU₁U', ?_, ?_, ?_, hmode sgn hY'pos, hmode (fun o => ¬ sgn o) hY'neg, ?_, ?_,
      hY₀U.union (hY'U.anti hUU₁),
      ((hin₁.subset Finset.subset_union_left).mono hU₁U').union hY'in, ?_, ?_⟩
    · rw [hcardins]
      have : U.card + (O.card + 1) * (2 * h - 2) = U.card + (2 * h - 2) + O.card * (2 * h - 2) :=
        by ring
      omega
    · intro s hs
      rw [mem_occSlots, Finset.mem_insert] at hs
      obtain ⟨hs1 | hs1, hs2⟩ := hs
      · obtain ⟨o', e⟩ := s
        simp only at hs1 hs2; subst hs1
        rw [hap_o]
        obtain ⟨h1, h2, h3⟩ := hap₀ e hs2
        exact ⟨h1, hU₁U' (hap₀U₁ e hs2), h2, h3⟩
      · have hs' : s ∈ occSlots O tri := mem_occSlots.2 ⟨hs1, hs2⟩
        rw [hap_O s hs']
        obtain ⟨h1, h2, h3, h4⟩ := hap' s hs'
        exact ⟨fun h' => h1 (hUU₁ h'), h2, h3, h4⟩
    · intro s hs s' hs' hss'
      rw [mem_occSlots, Finset.mem_insert] at hs hs'
      obtain ⟨hs1 | hs1, hs2⟩ := hs <;> obtain ⟨hs1' | hs1', hs2'⟩ := hs'
      · obtain ⟨o₁, e₁⟩ := s; obtain ⟨o₂, e₂⟩ := s'
        simp only at hs1 hs2 hs1' hs2' hss'; subst hs1; subst hs1'
        rw [hap_o, hap_o] at hss'
        rw [hinj₀ e₁ hs2 e₂ hs2' hss']
      · exfalso
        obtain ⟨o₁, e₁⟩ := s
        simp only at hs1 hs2 hss'; subst hs1
        have hs'' : s' ∈ occSlots O tri := mem_occSlots.2 ⟨hs1', hs2'⟩
        rw [hap_o, hap_O s' hs''] at hss'
        exact (hap' s' hs'').1 (hss' ▸ hap₀U₁ e₁ hs2)
      · exfalso
        obtain ⟨o₂, e₂⟩ := s'
        simp only at hs1' hs2' hss'; subst hs1'
        have hs'' : s ∈ occSlots O tri := mem_occSlots.2 ⟨hs1, hs2⟩
        rw [hap_o, hap_O s hs''] at hss'
        exact (hap' s hs'').1 (hss' ▸ hap₀U₁ e₂ hs2')
      · have h1 : s ∈ occSlots O tri := mem_occSlots.2 ⟨hs1, hs2⟩
        have h2 : s' ∈ occSlots O tri := mem_occSlots.2 ⟨hs1', hs2'⟩
        rw [hap_O s h1, hap_O s' h2] at hss'
        exact hinj' s h1 s' h2 hss'
    · rw [hWall]
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨hY₀Wd, ?_⟩,
        Finset.disjoint_union_right.2 ⟨?_, hY'Wd⟩⟩
      · exact Disjoint.mono_left Finset.subset_union_left (hdisj₁ _ hfreshall)
      · exact (Disjoint.mono_left Finset.subset_union_right (hdisj₁ _ hY'U₁)).symm
    · rw [hWall]
      have h1 := Finset.disjoint_union_left.1 hY₀B
      have h2 := Finset.disjoint_union_left.1 hY'B
      have heq : Y₀ ∪ Y' ∪ (W₀ ∪ (occSlots O tri).biUnion (fun s => wedgeOf s.2 (ap' s))) =
          (Y₀ ∪ W₀) ∪ (Y' ∪ (occSlots O tri).biUnion (fun s => wedgeOf s.2 (ap' s))) := by
        ext; simp only [Finset.mem_union]; tauto
      rw [heq]
      exact Finset.disjoint_union_left.2 ⟨hY₀B, hY'B⟩
    · rw [hcardins, Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (by omega)
    · intro ht
      rw [Finset.card_union_of_disjoint (Disjoint.mono_left Finset.subset_union_left
        (hdisj₁ _ hY'U₁)), h₀nine ht, hnine ht, hcardins]
      omega

theorem place_roots {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (hα : 0 < α) (hH3 : Apex H F α) (hH4 : Move H F α h)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d)
    (tri : ι → Finset V) (sgn : ι → Prop) (Ub : ℕ)
    (hwin1 : (Ub : ℝ) + 3 + 4 * d < α * Fintype.card V)
    (hwin2 : ((Ub : ℝ) + 1 + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∀ (O : Finset ι) (U : Finset V), (∀ o ∈ O, Root H (tri o) ∧ tri o ⊆ U) →
      U.card + O.card * (2 * h - 2) ≤ Ub →
      ∃ (Y : Finset (Sym2 V)) (ap : ι × Sym2 V → V) (U' : Finset V),
        U ⊆ U' ∧ U'.card ≤ U.card + O.card * (2 * h - 2) ∧
        (∀ s ∈ occSlots O tri, ap s ∉ U ∧ ap s ∈ U' ∧ ap s ∉ s.2 ∧
          IsAllowed H F (slotTri s.2 (ap s))) ∧
        (∀ s ∈ occSlots O tri, ∀ s' ∈ occSlots O tri, ap s = ap s' → s = s') ∧
        Basal H F (Y ∪ ((occSlots O tri).filter (fun s => sgn s.1)).biUnion
          (fun s => wedgeOf s.2 (ap s))) ∧
        Basal H F (Y ∪ ((occSlots O tri).filter (fun s => ¬ sgn s.1)).biUnion
          (fun s => wedgeOf s.2 (ap s))) ∧
        Disjoint Y ((occSlots O tri).biUnion (fun s => wedgeOf s.2 (ap s))) ∧
        Disjoint (Y ∪ (occSlots O tri).biUnion (fun s => wedgeOf s.2 (ap s))) B ∧
        Fresh U Y ∧ Inside U' Y ∧ Y.card ≤ O.card * (2 * h - 2).choose 2 := by
  intro O U ho hu
  obtain ⟨Y,ap,U',h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,_⟩ :=
    place_roots_tracked hα hH3 hH4.untracked B d hdeg tri sgn Ub hwin1 hwin2 O U ho hu
  exact ⟨Y,ap,U',h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩



/-- Edge counts for the construction, with occurrences counted with multiplicity. -/
def EdgeCount (m p k r : ℕ) : Prop :=
  3*k = p + 6*r ∧ m = 15*k + 39*r ∧ m ≤ 54*k ∧ 2*m + 13*p = 69*k

omit [Fintype V] in
private lemma slot_total {O : Finset ι} {tri : ι → Finset V}
    (ht : ∀ o ∈ O, (tri o).card = 3) : (occSlots O tri).card = 3*O.card := by
  unfold occSlots
  rw [card_biUnion]
  · calc
      _ = ∑ _o ∈ O, 3 := by
        refine sum_congr rfl fun o ho => ?_
        rw [card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), card_triEdges, ht o ho]
        rfl
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  · intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,he⟩ := mem_image.mp hj
    exact hn (Prod.mk.inj he).1.symm

private lemma balance (O : Finset ι) (tri : ι → Finset V) (sgn : ι → Prop)
    (P : Finset (Sym2 V)) (ht : ∀ o ∈ O, (tri o).card = 3)
    (hc : ∀ e, ((O.filter (fun o => sgn o ∧ e ∈ triEdges (tri o))).card : ℤ) =
      (O.filter (fun o => ¬ sgn o ∧ e ∈ triEdges (tri o))).card + if e ∈ P then 1 else 0) :
    3*O.card = P.card + 6*(O.filter (fun o => ¬ sgn o)).card := by
  have mass (q : ι → Prop) [DecidablePred q] :
      (∑ e : Sym2 V, ((O.filter (fun o => q o ∧ e ∈ triEdges (tri o))).card : ℤ)) =
        3*((O.filter q).card : ℤ) := by
    have point (e : Sym2 V) :
        ((O.filter (fun o => q o ∧ e ∈ triEdges (tri o))).card : ℤ) =
        ∑ o ∈ O.filter q, if e ∈ triEdges (tri o) then (1 : ℤ) else 0 := by
      rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one]
    simp_rw [point]
    rw [sum_comm]
    have per (o) (ho : o ∈ O.filter q) :
        (∑ e : Sym2 V, if e ∈ triEdges (tri o) then (1 : ℤ) else 0) = 3 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, card_triEdges, ht o (mem_filter.mp ho).1]
      norm_num
    rw [sum_congr rfl per, sum_const, nsmul_eq_mul, mul_comm]
  have h := sum_congr (rfl : (univ : Finset (Sym2 V)) = univ) (fun e _ => hc e)
  rw [sum_add_distrib,mass sgn,mass (fun o => ¬ sgn o),
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at h
  have hsplit := card_filter_add_card_filter_not (s := O) sgn
  omega

omit [Fintype V] in
private lemma wedge_total {H : Host V I} {F : Set (Multiset I)} {Sl : Finset σ}
    {base : σ → Sym2 V} {ap : σ → V} {U : Finset V} {P : Finset (Sym2 V)}
    (hs : SlotFamily H F base ap Sl U P) :
    (Sl.biUnion (fun s => wedgeOf (base s) (ap s))).card = 2 * Sl.card := by
  rw [card_biUnion (fun _ hi _ hj hne => hs.wedge_disjoint hi hj hne)]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun s h => ?_
  have he := (hs.tri s h).1
  generalize base s = e at he ⊢
  induction e using Sym2.ind with
  | _ u v =>
    rw [wedgeOf_mk]
    exact two_edges _ (mt Sym2.mk_isDiag_iff.mpr he)


theorem root_absorber_tracked {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (hα : 0 < α) (hH3 : Apex H F α) (hH4 : TrackedMove track H F α h)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d) (P : Finset (Sym2 V))
    (O : Finset ι) (tri : ι → Finset V) (sgn : ι → Prop) (hO : ∀ o ∈ O, Root H (tri o))
    (hcert : ∀ e, ((O.filter (fun o => sgn o ∧ e ∈ triEdges (tri o))).card : ℤ) =
      (O.filter (fun o => ¬ sgn o ∧ e ∈ triEdges (tri o))).card + if e ∈ P then 1 else 0)
    (Z : Finset V) (hPZ : Inside Z P) (Ub : ℕ)
    (hUb : (Z ∪ O.biUnion tri).card + O.card * (2 * h - 2) + 3 * O.card * (2 * h - 3) ≤ Ub)
    (hwin1 : (Ub : ℝ) + 3 + 4 * d < α * Fintype.card V)
    (hwin2 : ((Ub : ℝ) + 1 + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∃ A, IsAbsorber H F A P ∧ Disjoint A B ∧ Fresh (Z ∪ O.biUnion tri) A ∧
      ((Z ∪ O.biUnion tri) ∪ support A).card ≤
        (Z ∪ O.biUnion tri).card + O.card * (2 * h - 2) + 3 * O.card * (2 * h - 3) ∧
      A.card ≤ O.card * (4 * (2 * h - 2).choose 2 + 6) ∧
      (track = true → EdgeCount A.card P.card O.card (O.filter (fun o => ¬ sgn o)).card) := by
  set U₀ := Z ∪ O.biUnion tri
  have htriU₀ : ∀ o ∈ O, tri o ⊆ U₀ := fun o ho =>
    (Finset.subset_biUnion_of_mem tri ho).trans Finset.subset_union_right
  have hZU₀ : Z ⊆ U₀ := Finset.subset_union_left
  obtain ⟨Y, ap, U₁, hU₀₁, hU₁c, hap, hinj, hYpos, hYneg, hYWd, hYB, hYU₀, hYin, hYe,hY9⟩ :=
    place_roots_tracked hα hH3 hH4 B d hdeg tri sgn Ub hwin1 hwin2 O U₀
      (fun o ho => ⟨hO o ho, htriU₀ o ho⟩) (by omega)
  set Sl := occSlots O tri
  have hbaseU₀ : ∀ s ∈ Sl, ∀ p ∈ s.2, p ∈ U₀ := fun s hs p hp =>
    htriU₀ _ (mem_occSlots.1 hs).1 (mem_of_mem_triEdges (mem_occSlots.1 hs).2 hp)
  have hSF : SlotFamily H F Prod.snd ap Sl U₁ P :=
    ⟨fun s hs => ⟨not_isDiag_of_mem_triEdges (mem_occSlots.1 hs).2, (hap s hs).2.2.1,
      (hap s hs).2.2.2⟩, hinj, fun s hs s' hs' h' => (hap s hs).1 (hbaseU₀ s' hs' _ h'),
      fun s hs => ⟨fun p hp => hU₀₁ (hbaseU₀ s hs p hp), (hap s hs).2.1⟩,
      (hPZ.mono hZU₀).mono hU₀₁, fun e he s hs h' => (hap s hs).1 (hZU₀ (hPZ e he _ h'))⟩
  have hSC : SlotCount Prod.snd (fun s : ι × Sym2 V => sgn s.1) Sl P := by
    intro e
    have h1 := occSlots_filter_card (O := O) (tri := tri) sgn e
    have h2 := occSlots_filter_card (O := O) (tri := tri) (fun o => ¬ sgn o) e
    rw [h1, h2]; exact hcert e
  have hN : (Sl.filter (fun s => ¬ sgn s.1)).card ≤ 3 * O.card :=
    (Finset.card_filter_le _ _).trans (occSlots_card_le (fun o ho => (hO o ho).1))
  obtain ⟨J, hJneg, hJpos, hJB, hJU₁, hJc, hJe,hJ13⟩ :=
    pair_roots_tracked hα hH3 hH4 B d hdeg P Prod.snd ap (fun s => sgn s.1) Ub (by linarith)
      (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hwin2)
      (3 * O.card) Sl U₁ hN (by nlinarith) hSF hSC
  set Wpos := (Sl.filter (fun s => sgn s.1)).biUnion (fun s => wedgeOf s.2 (ap s))
  set Wneg := (Sl.filter (fun s => ¬ sgn s.1)).biUnion (fun s => wedgeOf s.2 (ap s))
  have hWall : Sl.biUnion (fun s => wedgeOf s.2 (ap s)) = Wpos ∪ Wneg := by
    show _ = (Sl.filter _).biUnion _ ∪ (Sl.filter _).biUnion _
    rw [← Finset.union_biUnion, Finset.filter_union_filter_not_eq]
  have hWposneg : Disjoint Wpos Wneg := by
    rw [Finset.disjoint_biUnion_left]
    intro s hs
    exact hSF.wedge_disjoint_biUnion (Finset.mem_filter.1 hs).1 _ (Finset.filter_subset _ _)
      (fun h' => (Finset.mem_filter.1 h').2 (Finset.mem_filter.1 hs).2)
  have hWposin : Inside U₁ Wpos := hSF.inside_wedges _ (Finset.filter_subset _ _)
  have hWnegin : Inside U₁ Wneg := hSF.inside_wedges _ (Finset.filter_subset _ _)
  have hYWpos : Disjoint Y Wpos := Disjoint.mono_right (by rw [hWall]; exact
    Finset.subset_union_left) hYWd
  have hYWneg : Disjoint Y Wneg := Disjoint.mono_right (by rw [hWall]; exact
    Finset.subset_union_right) hYWd
  have hPU₁ : Inside U₁ P := hSF.insideP
  have hWP : ∀ X ⊆ Sl, Disjoint (X.biUnion (fun s => wedgeOf s.2 (ap s))) P := by
    intro X hX
    rw [Finset.disjoint_biUnion_left]
    intro s hs
    rw [Finset.disjoint_right]
    intro f hf
    exact not_mem_wedgeOf_of_not_mem (hSF.apexP f hf s (hX hs))
  have hYP : Disjoint Y P := ((hPZ.mono hZU₀).disjoint_fresh hYU₀).symm
  have hJP : Disjoint J P := (hPU₁.disjoint_fresh hJU₁).symm
  refine ⟨Y ∪ (Wpos ∪ Wneg) ∪ J, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hYP,
      Finset.disjoint_union_left.2 ⟨hWP _ (Finset.filter_subset _ _),
        hWP _ (Finset.filter_subset _ _)⟩⟩, hJP⟩
  · have heq : Y ∪ (Wpos ∪ Wneg) ∪ J = (Y ∪ Wpos) ∪ (J ∪ Wneg) := by
      ext; simp only [Finset.mem_union]; tauto
    rw [heq]
    refine Basal.union hYpos hJneg ?_
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2
      ⟨hYin.disjoint_fresh hJU₁, hYWneg⟩, Finset.disjoint_union_right.2
      ⟨hWposin.disjoint_fresh hJU₁, hWposneg⟩⟩
  · have heq : Y ∪ (Wpos ∪ Wneg) ∪ J ∪ P = (Y ∪ Wneg) ∪ (J ∪ Wpos ∪ P) := by
      ext; simp only [Finset.mem_union]; tauto
    rw [heq]
    refine Basal.union hYneg hJpos ?_
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2
      ⟨Finset.disjoint_union_right.2 ⟨hYin.disjoint_fresh hJU₁, hYWpos⟩, hYP⟩,
      Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
      ⟨hWnegin.disjoint_fresh hJU₁, hWposneg.symm⟩, hWP _ (Finset.filter_subset _ _)⟩⟩
  · rw [← hWall]
    exact Finset.disjoint_union_left.2 ⟨hYB, hJB⟩
  · rw [← hWall]
    exact (hYU₀.union (fresh_wedges (fun s hs => (hap s hs).1))).union (hJU₁.anti hU₀₁)
  · have hsub : U₀ ∪ support (Y ∪ (Wpos ∪ Wneg) ∪ J) ⊆ U₁ ∪ support J := by
      rw [support_union, support_union, support_union]
      intro w hw
      simp only [Finset.mem_union] at hw ⊢
      rcases hw with hw | ((hw | hw | hw) | hw)
      · exact Or.inl (hU₀₁ hw)
      · exact Or.inl (support_subset_of_inside hYin hw)
      · exact Or.inl (support_subset_of_inside hWposin hw)
      · exact Or.inl (support_subset_of_inside hWnegin hw)
      · exact Or.inr hw
    refine (Finset.card_le_card hsub).trans (hJc.trans ?_)
    omega
  · have hSl : Sl.card ≤ 3 * O.card := occSlots_card_le (fun o ho => (hO o ho).1)
    have hW : (Wpos ∪ Wneg).card ≤ 2 * Sl.card := by
      rw [← hWall]
      refine Finset.card_biUnion_le.trans ?_
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun s _ => ?_
      refine Finset.card_image_le.trans ?_
      induction s.2 using Sym2.ind with
      | _ x y => rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    have : 3 * O.card * (2 * h - 2).choose 2 = O.card * (3 * (2 * h - 2).choose 2) := by ring
    nlinarith
  · intro ht
    have hbal := balance O tri sgn P (fun o ho => (hO o ho).1) hcert
    have hslots : Sl.card = 3*O.card := slot_total (fun o ho => (hO o ho).1)
    have hneg : (Sl.filter (fun s => ¬ sgn s.1)).card =
        3*(O.filter (fun o => ¬ sgn o)).card := by
      have he : Sl.filter (fun s => ¬ sgn s.1) =
          occSlots (O.filter (fun o => ¬ sgn o)) tri := by
        ext s
        simp only [Sl, mem_filter, mem_occSlots]
        exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
      rw [he]
      exact slot_total (fun o ho => (hO o (mem_filter.mp ho).1).1)
    have hw : (Wpos ∪ Wneg).card = 2 * Sl.card := by
      rw [← hWall]
      exact wedge_total hSF
    have hdis := (hYin.union (hWposin.union hWnegin)).disjoint_fresh hJU₁
    have heq := hJ13 ht
    rw [hneg] at heq
    rw [card_union_of_disjoint hdis, card_union_of_disjoint (by rw [← hWall]; exact hYWd :
      Disjoint Y (Wpos ∪ Wneg)),hw,hslots,hY9 ht,heq]
    unfold EdgeCount
    clear * - hbal
    omega

theorem root_absorber {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (hα : 0 < α) (hH3 : Apex H F α) (hH4 : Move H F α h)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d) (P : Finset (Sym2 V))
    (O : Finset ι) (tri : ι → Finset V) (sgn : ι → Prop) (hO : ∀ o ∈ O, Root H (tri o))
    (hcert : ∀ e, ((O.filter (fun o => sgn o ∧ e ∈ triEdges (tri o))).card : ℤ) =
      (O.filter (fun o => ¬ sgn o ∧ e ∈ triEdges (tri o))).card + if e ∈ P then 1 else 0)
    (Z : Finset V) (hPZ : Inside Z P) (Ub : ℕ)
    (hUb : (Z ∪ O.biUnion tri).card + O.card * (2 * h - 2) + 3 * O.card * (2 * h - 3) ≤ Ub)
    (hwin1 : (Ub : ℝ) + 3 + 4 * d < α * Fintype.card V)
    (hwin2 : ((Ub : ℝ) + 1 + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∃ A, IsAbsorber H F A P ∧ Disjoint A B ∧ Fresh (Z ∪ O.biUnion tri) A ∧
      ((Z ∪ O.biUnion tri) ∪ support A).card ≤
        (Z ∪ O.biUnion tri).card + O.card * (2 * h - 2) + 3 * O.card * (2 * h - 3) ∧
      A.card ≤ O.card * (4 * (2 * h - 2).choose 2 + 6) := by
  obtain ⟨A,ha,hb,hf,hu,hc,_⟩ := root_absorber_tracked hα hH3 hH4.untracked
    B d hdeg P O tri sgn hO hcert Z hPZ Ub hUb hwin1 hwin2
  exact ⟨A,ha,hb,hf,hu,hc⟩

/-- Cost of the two Table 1 models for a specified signed representation. -/
theorem root_absorber_exact {H : Host V I} {F : Set (Multiset I)} {α : ℝ} {h : ℕ}
    (hα : 0 < α) (hH3 : Apex H F α) (hH4 : TrackedMove true H F α h)
    (B : Finset (Sym2 V)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d) (P : Finset (Sym2 V))
    (O : Finset ι) (tri : ι → Finset V) (sgn : ι → Prop) (hO : ∀ o ∈ O, Root H (tri o))
    (hcert : ∀ e, ((O.filter (fun o => sgn o ∧ e ∈ triEdges (tri o))).card : ℤ) =
      (O.filter (fun o => ¬ sgn o ∧ e ∈ triEdges (tri o))).card + if e ∈ P then 1 else 0)
    (Z : Finset V) (hPZ : Inside Z P) (Ub : ℕ)
    (hUb : (Z ∪ O.biUnion tri).card + O.card * (2 * h - 2) + 3 * O.card * (2 * h - 3) ≤ Ub)
    (hwin1 : (Ub : ℝ) + 3 + 4 * d < α * Fintype.card V)
    (hwin2 : ((Ub : ℝ) + 1 + h + 5 * d) * 2 ^ Nat.choose h 2 ≤ α / 2 * Fintype.card V) :
    ∃ A, IsAbsorber H F A P ∧ Disjoint A B ∧ Fresh (Z ∪ O.biUnion tri) A ∧
      ((Z ∪ O.biUnion tri) ∪ support A).card ≤
        (Z ∪ O.biUnion tri).card + O.card * (2 * h - 2) + 3 * O.card * (2 * h - 3) ∧
      EdgeCount A.card P.card O.card (O.filter (fun o => ¬ sgn o)).card := by
  obtain ⟨A,ha,hb,hf,hu,_,hc⟩ := root_absorber_tracked hα hH3 hH4
    B d hdeg P O tri sgn hO hcert Z hPZ Ub hUb hwin1 hwin2
  exact ⟨A,ha,hb,hf,hu,hc rfl⟩


open DLP
variable {W : Type} [Fintype W]

theorem apex_and_move_exact {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ρ/4096 ∧ ∃ N : ℕ,
      ∀ (W : Type) [Fintype W] (C : Complex W) {d η : ℝ},
        N ≤ Fintype.card W → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
        Apex (TypedEncoding.host C) (TypedEncoding.types C) h ∧
        TrackedMove true (TypedEncoding.host C) (TypedEncoding.types C) h 15 := by
  obtain ⟨h,hh,hs,N,hN⟩ := physical_hinges_exact hr hr'
  refine ⟨h,hh,hs,N,?_⟩
  intro W _ C d η hn hd hd' he hc
  have clique {T : Finset W} (ht : Root (TypedEncoding.host C) T) : C.graph.IsNClique 3 T :=
    ⟨fun x hx y hy hxy => ht.2 x hx y hy hxy,ht.1⟩
  constructor
  · intro a b c ht X hX
    have hab := (SimpleGraph.is3Clique_triple_iff.mp (clique ht)).1
    have hl := C.link_card_lower hd hab
    have hlt : X.card < (C.link a b).card := by
      have hh' : h ≤ 1-2*d-η := by linarith
      exact Nat.cast_lt.mp (hX.trans_le
        ((mul_le_mul_of_nonneg_right hh' C.order_nonneg).trans hl))
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hlt
    exact ⟨x,(TypedEncoding.isAllowed_iff C _).mpr (C.mem_link.mp hx),hx'⟩
  · refine ⟨by norm_num,?_⟩
    intro u v a b hab ha hb U B k hk hwin _
    have hk' : ∀ w, (degIn B w : ℝ) ≤ h*C.order := by
      intro w
      refine (Nat.cast_le.mpr (hk w)).trans ?_
      unfold Complex.order
      linarith [Nat.cast_nonneg (α := ℝ) U.card,Nat.cast_nonneg (α := ℝ) k]
    have hu : (U.card : ℝ)+4 ≤ 2*h*C.order := by
      unfold Complex.order
      linarith [Nat.cast_nonneg (α := ℝ) U.card,Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨J,hJ,hB,hdis,hU,hcJ,h13⟩ := hN W C hn hd hd' he hc u v a b hab
      (clique ha) (clique ⟨hb.1,hb.2.1⟩) B U hk' hu
    exact ⟨J,hJ,hB,hdis,hU,by omega,fun _ => h13⟩

theorem apex_and_move {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    ∃ h : ℝ, 0 < h ∧ h ≤ ρ/4096 ∧ ∃ N : ℕ,
      ∀ (W : Type) [Fintype W] (C : Complex W) {d η : ℝ},
        N ≤ Fintype.card W → C.Dense d η → d ≤ 1/4+h → η ≤ h → cutBound C ρ →
        Apex (TypedEncoding.host C) (TypedEncoding.types C) h ∧
        Move (TypedEncoding.host C) (TypedEncoding.types C) h 15 := by
  obtain ⟨h,hh,hs,N,hN⟩ := apex_and_move_exact hr hr'
  refine ⟨h,hh,hs,N,?_⟩
  intro W _ C d η hn hd hd' he hc
  obtain ⟨ha,hm⟩ := hN W C hn hd hd' he hc
  refine ⟨ha,hm.1,?_⟩
  intro u v a b hab hr hb U B k hk hw hw'
  obtain ⟨J,hJ,hB,hdis,hU,hcJ,_⟩ := hm.2 hab hr hb U B k hk hw hw'
  exact ⟨J,hJ,hB,hdis,hU,hcJ⟩

#print axioms root_absorber
#print axioms apex_and_move

open PartitionedTriangleAbsorption.BlowupB PartitionedTriangleAbsorption.OnePart
open Slots


/-- Directly expand the integer identity into positive and negative occurrences. -/
theorem certificate_absorber_tracked (C : Complex W) {α : ℝ} (hα : 0 < α)
    (ha : Apex (TypedEncoding.host C) (TypedEncoding.types C) α)
    (hm : TrackedMove track (TypedEncoding.host C) (TypedEncoding.types C) α 15)
    (B : Finset (Sym2 W)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d) (P : Finset (Sym2 W))
    (K : ℕ) (cert : PhysCostZ part1 triFam C.graph (indZ P) K)
    (Z : Finset W) (hPZ : Inside Z P)
    (hwin1 : (Z.card : ℝ) + 112*K + 3 + 4*d < α * C.order)
    (hwin2 : ((Z.card : ℝ) + 112*K + 16 + 5*d) * 2 ^ (105 : ℕ) ≤ α/2*C.order) :
    ∃ A, IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) A P ∧
      Disjoint A B ∧ Fresh Z A ∧ A.card ≤ K * 1518 ∧
      (track = true → ∃ k r, k ≤ K ∧ EdgeCount A.card P.card k r) := by
  obtain ⟨J,inst,t,c,⟨hcopy,hid⟩,hcost⟩ := cert
  let tri (o : Occ c) := t o.1
  let sgn (o : Occ c) := 0 < c o.1
  let : DecidablePred sgn := fun _ => Classical.propDecidable _
  let O : Finset (Occ c) := univ
  have hO : O.card ≤ K := by
    simp only [O,card_univ,Occ,Fintype.card_sigma,Fintype.card_fin]
    have h : ((∑ j, (c j).natAbs : ℕ) : ℤ) ≤ K := by
      rw [Nat.cast_sum]
      simpa only [Int.natCast_natAbs] using hcost
    exact_mod_cast h
  have hroot (o) (_ : o ∈ O) : Root (TypedEncoding.host C) (tri o) :=
    ⟨(hcopy o.1).1.card_eq,fun x hx y hy hxy => (hcopy o.1).1.isClique hx hy hxy⟩
  have hc (e : Sym2 W) :
      ((O.filter (fun o => sgn o ∧ e ∈ triEdges (tri o))).card : ℤ) =
      (O.filter (fun o => ¬sgn o ∧ e ∈ triEdges (tri o))).card + if e ∈ P then 1 else 0 := by
    have h := hid e
    simp only [indZ,edges_agree] at h
    change _ = _ + (if e ∈ P then (1 : ℤ) else 0)
    rw [h]
    simp only [O,card_filter,Nat.cast_sum,Fintype.sum_sigma,sgn,tri,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases he : e ∈ triEdges (t j)
    · by_cases hj : 0 < c j
      · simp [he,hj,abs_of_pos hj]
      · simp [he,hj,abs_of_nonpos (not_lt.mp hj)]
    · simp [he]
  have htri := card_biUnion_le_card_mul O tri 3 (fun o ho => (hroot o ho).1.le)
  have hu : (Z ∪ O.biUnion tri).card + O.card * (2 * 15 - 2) + 3 * O.card * (2 * 15 - 3)
      ≤ Z.card + 112*K := by
    have := card_union_le Z (O.biUnion tri)
    omega
  obtain ⟨A,hA,hB,hF,_,hsize,hcount⟩ := root_absorber_tracked hα ha hm B d hdeg P O tri sgn hroot (by
    intro e
    convert hc e using 1) Z hPZ
    (Z.card + 112*K) hu (by push_cast; exact hwin1)
    (by
      rw [show Nat.choose 15 2 = 105 by decide]
      push_cast
      unfold Complex.order at hwin2
      convert hwin2 using 1
      ring)
  refine ⟨A,hA,hB,hF.anti subset_union_left,?_,fun ht => ⟨_,_,hO,hcount ht⟩⟩
  exact hsize.trans (Nat.mul_le_mul hO (by decide))

theorem certificate_absorber (C : Complex W) {α : ℝ} (hα : 0 < α)
    (ha : Apex (TypedEncoding.host C) (TypedEncoding.types C) α)
    (hm : Move (TypedEncoding.host C) (TypedEncoding.types C) α 15)
    (B : Finset (Sym2 W)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d) (P : Finset (Sym2 W))
    (K : ℕ) (cert : PhysCostZ part1 triFam C.graph (indZ P) K)
    (Z : Finset W) (hPZ : Inside Z P)
    (hwin1 : (Z.card : ℝ) + 112*K + 3 + 4*d < α * C.order)
    (hwin2 : ((Z.card : ℝ) + 112*K + 16 + 5*d) * 2 ^ (105 : ℕ) ≤ α/2*C.order) :
    ∃ A, IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) A P ∧
      Disjoint A B ∧ Fresh Z A ∧ A.card ≤ K * 1518 := by
  obtain ⟨A,ha,hb,hf,hc,_⟩ := certificate_absorber_tracked C hα ha hm.untracked
    B d hdeg P K cert Z hPZ hwin1 hwin2
  exact ⟨A,ha,hb,hf,hc⟩

theorem certificate_absorber_exact (C : Complex W) {α : ℝ} (hα : 0 < α)
    (ha : Apex (TypedEncoding.host C) (TypedEncoding.types C) α)
    (hm : TrackedMove true (TypedEncoding.host C) (TypedEncoding.types C) α 15)
    (B : Finset (Sym2 W)) (d : ℕ) (hdeg : ∀ x, degIn B x ≤ d) (P : Finset (Sym2 W))
    (K : ℕ) (cert : PhysCostZ part1 triFam C.graph (indZ P) K)
    (Z : Finset W) (hPZ : Inside Z P)
    (hwin1 : (Z.card : ℝ) + 112*K + 3 + 4*d < α * C.order)
    (hwin2 : ((Z.card : ℝ) + 112*K + 16 + 5*d) * 2 ^ (105 : ℕ) ≤ α/2*C.order) :
    ∃ A, IsAbsorber (TypedEncoding.host C) (TypedEncoding.types C) A P ∧
      Disjoint A B ∧ Fresh Z A ∧ ∃ k r, k ≤ K ∧ EdgeCount A.card P.card k r := by
  obtain ⟨A,ha,hb,hf,_,hc⟩ := certificate_absorber_tracked C hα ha hm
    B d hdeg P K cert Z hPZ hwin1 hwin2
  exact ⟨A,ha,hb,hf,hc rfl⟩

#print axioms root_absorber_exact
#print axioms certificate_absorber_exact

#print axioms certificate_absorber

end DLP.PaperD.Below.Rooted
end
-- END CHECK
