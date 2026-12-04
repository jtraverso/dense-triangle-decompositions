module

public import FourClassObstruction
public import TriangleIncidence
public import LeeAssemblyCounts

@[expose] public section


namespace DLP.PaperC

open Finset SimpleGraph TypedTriangle SlackTransfer.LeeFamily DLP.Structural
open scoped Classical BigOperators symmDiff

noncomputable section

/-- Every pair of distinct vertices has at least this many permitted completions. -/
def CompleteCodegreeAtLeast {V : Type} [Fintype V] [DecidableEq V]
    (C : Complex V) (k : ℕ) : Prop :=
  ∀ u v, u ≠ v → k ≤ (C.link u v).card

private theorem complete_nbrs_card {n : ℕ} (C : Complex (Fin n))
    (hG : C.graph = ⊤) (u : Fin n) : (C.nbrs u).card = n-1 := by
  have he : C.nbrs u = (univ : Finset (Fin n)).erase u := by
    ext w
    simp [Complex.mem_nbrs,hG,ne_comm]
  rw [he,card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin]

private theorem complete_missing_add_link {n : ℕ} (C : Complex (Fin n))
    (hG : C.graph = ⊤) {u v : Fin n} (huv : u ≠ v) :
    (C.missing u v).card + (C.link u v).card = n-2 := by
  have he : C.common u v = ((univ : Finset (Fin n)).erase u).erase v := by
    ext w
    simp only [C.mem_common,hG,top_adj,mem_erase,mem_univ,and_true]
    tauto
  rw [C.missing_card_add_link,he,card_erase_of_mem (by simp [huv.symm]),
    card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin]
  omega

private theorem complete_divisibility {n : ℕ} (G : SimpleGraph (Fin n))
    (hG : G = ⊤) (hmod : n % 6 = 1 ∨ n % 6 = 3) :
    (∀ v, Even (G.degree v)) ∧ 3 ∣ G.edgeFinset.card := by
  have hEven : Even (n-1) := ⟨(n-1)/2,by omega⟩
  constructor
  · intro v
    have he : G.neighborFinset v = (univ : Finset (Fin n)).erase v := by
      ext w
      simp [hG,ne_comm]
    rw [← G.card_neighborFinset_eq_degree,he,card_erase_of_mem (mem_univ v),
      card_univ,Fintype.card_fin]
    exact hEven
  · have he : G.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      ext e
      simp only [mem_edgeFinset,hG]
    rw [he,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin,Nat.choose_two_right,
      Nat.mul_div_assoc _ (show 2 ∣ n-1 by omega)]
    rcases hmod with h | h
    · exact dvd_mul_of_dvd_right (show 3 ∣ (n-1)/2 by omega) n
    · exact dvd_mul_of_dvd_left (show 3 ∣ n by omega) _

private theorem lee_class_card {V : Type} [Fintype V] (c : V → Fin 4) (i : Fin 4) :
    (univ.filter fun x => c x = i).card = Fintype.card {x : V // c x = i} :=
  (Fintype.card_of_subtype _ (fun _ => by simp)).symm

/-- A class with a Lee-bad completion pair outside it fits entirely
inside that pair's missing codegree. -/
private theorem complete_lee_class_card_le {V : Type} [Fintype V] [DecidableEq V]
    (C : Complex V) (hG : C.graph = ⊤) (c : V → Fin 4)
    (hface : ∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0)
    (M : ℕ) (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M)
    (k : Fin 4) {u v : V} (huv : u ≠ v) (hu : c u ≠ k) (hv : c v ≠ k)
    (hk : color (c u)+color (c v)+color k = 0) :
    Fintype.card {x : V // c x = k} ≤ M := by
  rw [← lee_class_card]
  refine (card_le_card ?_).trans (hM u v (by simpa [hG] using huv))
  intro w hw
  have hc : c w = k := (mem_filter.mp hw).2
  have huw : u ≠ w := fun h => hu (h ▸ hc)
  have hvw : v ≠ w := fun h => hv (h ▸ hc)
  apply mem_sdiff.mpr
  refine ⟨(C.mem_common).mpr ⟨by simpa [hG] using huw,by simpa [hG] using hvw⟩,?_⟩
  intro h
  have ht := hface _ (C.mem_link.mp h)
  apply ht
  simpa [sum_insert,huv,huw,hvw,add_assoc, hc] using hk

private theorem complete_lee_bounds {V : Type} [Fintype V] [DecidableEq V]
    (C : Complex V) (hG : C.graph = ⊤) (c : V → Fin 4)
    (hclass : ∀ i, 1 < Fintype.card {v : V // c v = i})
    (hface : ∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0)
    (M : ℕ) (hM : ∀ u v, C.graph.Adj u v → (C.missing u v).card ≤ M) :
    ∀ i, Fintype.card {x : V // c x = i} ≤ M := by
  have hpos (i : Fin 4) : 1 < (univ.filter fun x => c x = i).card := by
    rw [lee_class_card]
    exact hclass i
  obtain ⟨a,a',ha,ha',haa⟩ := one_lt_card_iff.mp (hpos 1)
  obtain ⟨b,hb⟩ := card_pos.mp ((by decide : 0 < 1).trans (hpos 2))
  obtain ⟨d,hd⟩ := card_pos.mp ((by decide : 0 < 1).trans (hpos 3))
  replace ha : c a = 1 := (mem_filter.mp ha).2
  replace ha' : c a' = 1 := (mem_filter.mp ha').2
  replace hb : c b = 2 := (mem_filter.mp hb).2
  replace hd : c d = 3 := (mem_filter.mp hd).2
  have hab : a ≠ b := fun h => (by decide : (1 : Fin 4) ≠ 2) (ha.symm.trans (h ▸ hb))
  have had : a ≠ d := fun h => (by decide : (1 : Fin 4) ≠ 3) (ha.symm.trans (h ▸ hd))
  have hbd : b ≠ d := fun h => (by decide : (2 : Fin 4) ≠ 3) (hb.symm.trans (h ▸ hd))
  intro i
  have h := complete_lee_class_card_le C hG c hface M hM
  fin_cases i
  · exact h 0 haa (by rw [ha]; decide) (by rw [ha']; decide) (by rw [ha,ha']; decide)
  · exact h 1 hbd (by rw [hb]; decide) (by rw [hd]; decide) (by rw [hb,hd]; decide)
  · exact h 2 had (by rw [ha]; decide) (by rw [hd]; decide) (by rw [ha,hd]; decide)
  · exact h 3 hab (by rw [ha]; decide) (by rw [hb]; decide) (by rw [ha,hb]; decide)

set_option maxHeartbeats 1200000 in
/-- The complete-skeleton specialization of the four-class criterion,
with the sharper upper bound on every class. -/
theorem complete_lee_obstruction :
    ∃ N : ℕ, 200 ≤ N ∧
      ∀ (n : ℕ) (C : Complex (Fin n)) (M : ℕ),
        N ≤ n → C.graph = ⊤ → (n % 6 = 1 ∨ n % 6 = 3) →
        200*M ≤ 51*n → (∀ u v, u ≠ v → (C.missing u v).card ≤ M) →
        (¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (edges (TypedEncoding.host C)) Q) →
        ∃ c : Fin n → Fin 4,
          (∀ i, Fintype.card {v : Fin n // c v = i} ≤ M) ∧
          (∀ T ∈ C.faces, (∑ v ∈ T, color (c v)) ≠ 0) ∧
          (∑ e ∈ C.graph.edgeFinset, leeEdgeWeight (color ∘ c) e) = 2 := by
  obtain ⟨N,hN⟩ := paperC_four_class_obstruction (1/25) (by norm_num)
  refine ⟨max 200 N,Nat.le_max_left _ _,?_⟩
  intro n C M hn hG hmod hm hmissing hno
  have hn₀ := (Nat.le_max_left 200 N).trans hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM (u v : Fin n) (h : C.graph.Adj u v) : (C.missing u v).card ≤ M :=
    hmissing u v h.ne
  have hDense : C.Dense (1/(n : ℝ)) ((M : ℝ)/n) := by
    constructor
    · intro u
      have hor : C.order = (n : ℝ) := by simp [Complex.order]
      have hd : C.degree u = (n : ℝ)-1 := by
        unfold Complex.degree
        rw [complete_nbrs_card C hG,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      rw [hor,hd]
      field_simp
      exact le_rfl
    · intro u v huv
      have hor : C.order = (n : ℝ) := by simp [Complex.order]
      rw [hor,div_mul_cancel₀ _ hn'.ne']
      exact_mod_cast hM u v huv
  have hbudget : (1/(n : ℝ))/OptimizedAnalytic.alpha +
      ((M : ℝ)/n)/OptimizedAnalytic.beta ≤ 1-1/25 := by
    have hReal : (200 : ℝ)*M ≤ 51*n := by exact_mod_cast hm
    have h200 : (200 : ℝ) ≤ n := by exact_mod_cast hn₀
    unfold OptimizedAnalytic.alpha OptimizedAnalytic.beta
    have hEq : (1/(n : ℝ))/(137/637) + ((M : ℝ)/n)/(137/500) =
        (637+500*(M : ℝ))/(137*n) := by field_simp
    rw [hEq,div_le_iff₀ (by positivity)]
    linarith only [hReal,h200]
  obtain ⟨hdeg,hedges⟩ := complete_divisibility C.graph hG hmod
  have hregion : 3*M+6*1 < n := by omega
  obtain ⟨c,hclass,hface,htarget⟩ :=
    (hN n C 1 M ((Nat.le_max_right _ _).trans hn) hDense (by positivity)
      (by positivity) hbudget (by intro u; rw [complete_nbrs_card C hG]; omega)
      hM hregion hdeg hedges).mp hno
  exact ⟨c, complete_lee_bounds C hG c (fun i => (by decide : 1 ≤ 4*1+1).trans_lt (hclass i))
    hface M hM,hface,htarget⟩

/-- The forcing half of the exact Steiner triple system threshold. -/
theorem complete_exact_codegree_upper :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)),
      N ≤ n → C.graph = ⊤ → (n % 6 = 1 ∨ n % 6 = 3) →
      CompleteCodegreeAtLeast C (3*n/4-1) →
      ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (edges (TypedEncoding.host C)) Q := by
  obtain ⟨N,h200,hN⟩ := complete_lee_obstruction
  refine ⟨N,?_⟩
  intro n C hn hG hmod hcode
  by_contra hno
  let M := (n+3)/4-1
  have hn' := h200.trans hn
  have hm : 200*M ≤ 51*n := by dsimp [M]; omega
  have hM (u v : Fin n) (huv : u ≠ v) : (C.missing u v).card ≤ M := by
    have h := complete_missing_add_link C hG huv
    have hk := hcode u v huv
    dsimp [M]
    omega
  obtain ⟨c,hbound,_,_⟩ := hN n C M hn hG hmod hm hM hno
  have hsum : (∑ i : Fin 4, Fintype.card {v : Fin n // c v = i}) = n := by
    simpa using Fintype.sum_fiberwise c (fun _ : Fin n => (1 : ℕ))
  have hb : n ≤ 4*M := by
    rw [← hsum]
    exact (sum_le_sum (fun i _ => hbound i)).trans (by simp)
  dsimp [M] at hb
  omega

private def fourClassCharge (a : Fin 4 → ℕ) : ZMod 4 :=
  (a 0 : ZMod 4)*((a 0 : ZMod 4)-1) -
  (a 0 : ZMod 4)*((a 1 : ZMod 4)+a 2+a 3) +
  2*((a 1 : ZMod 4)*a 2+(a 1 : ZMod 4)*a 3+(a 2 : ZMod 4)*a 3)

set_option maxHeartbeats 2000000 in
private theorem complete_lee_charge {n : ℕ} (c : Fin n → Fin 4) (a : Fin 4 → ℕ)
    (hc : ∀ i, Fintype.card {v : Fin n // c v = i} = a i) :
    (∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, leeEdgeWeight (color ∘ c) e) =
      fourClassCharge a := by
  let G : SimpleGraph (Fin n) := ⊤
  let f : Sym2 (Fin n) → ℤ := Sym2.lift
    ⟨fun u v => DLP.Structural.leeWeight (c u) (c v),
      fun u v => DLP.Structural.leeWeight_symm _ _⟩
  have hpair : G.edgeFinset = (univ : Finset (Fin n)).sym2.filter (fun e => ¬e.IsDiag) := by
    ext e
    induction e using Sym2.ind with
    | _ u v => simp [G]
  have hsum : (∑ e ∈ G.edgeFinset, f e) = leeTarget G c := by
    rw [hpair,sum_sym2_filter_not_isDiag]
    have he : ((univ : Finset (Fin n)).offDiag.filter fun p => p.1 < p.2) =
        (univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 := by
      ext p
      simp only [mem_filter,mem_offDiag,mem_univ,true_and]
      exact and_iff_right_of_imp ne_of_lt
    change (∑ p ∈ ((univ : Finset (Fin n)).offDiag.filter fun p => p.1 < p.2),
      f s(p.1,p.2)) = _
    rw [he,sum_filter,Fintype.sum_prod_type]
    unfold leeTarget
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    by_cases h : u < v
    · simp [G,h,ne_of_lt h,f]
    · simp [h]
  have hweight (e : Sym2 (Fin n)) : (f e : ZMod 4) = leeEdgeWeight (color ∘ c) e := by
    induction e using Sym2.ind with
    | _ u v =>
      change (DLP.Structural.leeWeight (c u) (c v) : ZMod 4) =
        SlackTransfer.LeeFamily.leeWeight (color (c u)) (color (c v))
      generalize c u = i
      generalize c v = j
      revert i j
      decide
  have hcounts (i : Fin 4) : colourCount c i = (a i : ℤ) := by
    rw [colourCount_eq_card,lee_class_card,hc]
  have hmissing (u : Fin n) (i : Fin 4) :
      colourMissing G c u i = if c u = i then 1 else 0 := by
    have he (v : Fin n) :
        (if c v = i ∧ ¬G.Adj u v then (1 : ℤ) else 0) =
          if v = u then (if c u = i then 1 else 0) else 0 := by
      by_cases h : v = u
      · subst v
        simp
      · simp [G,h,Ne.symm h]
    simp [colourMissing,he]
  have hdegree (u : Fin n) (i : Fin 4) :
      colourDegree G c u i = (a i : ℤ) - (if c u = i then 1 else 0) := by
    have h := colourDegree_add_missing G c u i
    rw [hmissing,hcounts] at h
    linarith
  have hrow (u : Fin n) :
      (∑ i : Fin 4, DLP.Structural.leeWeight (c u) i * colourDegree G c u i) =
        (∑ i : Fin 4, DLP.Structural.leeWeight (c u) i * (a i : ℤ)) -
          DLP.Structural.leeWeight (c u) (c u) := by
    simp_rw [hdegree,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero]
    congr 1
    exact sum_eq_single (c u) (fun i _ h => by simp [Ne.symm h]) (by simp) |>.trans (by simp)
  have htotal : orderedLeeTarget G c =
      (∑ i : Fin 4, (∑ j : Fin 4, DLP.Structural.leeWeight i j * (a j : ℤ)) * (a i : ℤ)) -
        (∑ i : Fin 4, DLP.Structural.leeWeight i i * (a i : ℤ)) := by
    unfold orderedLeeTarget
    calc
      _ = ∑ u : Fin n, ∑ i : Fin 4, DLP.Structural.leeWeight (c u) i * colourDegree G c u i :=
        sum_congr rfl (fun u _ => weightedDegree_by_colour G c u)
      _ = _ := by
        simp_rw [hrow]
        rw [sum_sub_distrib,
          sum_by_colour c (fun i => ∑ j, DLP.Structural.leeWeight i j * (a j : ℤ)),
          sum_by_colour c (fun i => DLP.Structural.leeWeight i i)]
        simp only [hcounts]
  have hpoly : leeTarget G c =
      (a 0 : ℤ)*((a 0 : ℤ)-1) - (a 0 : ℤ)*((a 1 : ℤ)+a 2+a 3) +
        2*((a 1 : ℤ)*a 2+(a 1 : ℤ)*a 3+(a 2 : ℤ)*a 3) := by
    have ht := orderedLeeTarget_eq_two_mul G c
    rw [htotal] at ht
    norm_num [Fin.sum_univ_succ,DLP.Structural.leeWeight] at ht
    nlinarith only [ht]
  change (∑ e ∈ G.edgeFinset, leeEdgeWeight (color ∘ c) e) = _
  simp_rw [← hweight]
  rw [← Int.cast_sum,hsum,hpoly]
  push_cast
  rfl

private theorem exists_complete_coloring (n : ℕ) (a : Fin 4 → ℕ) (ha : ∑ i, a i = n) :
    ∃ c : Fin n → Fin 4, ∀ i, Fintype.card {v : Fin n // c v = i} = a i := by
  let e : (Σ i : Fin 4, Fin (a i)) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [ha])
  refine ⟨fun v => (e.symm v).1,?_⟩
  intro i
  let f : {w : (Σ j : Fin 4, Fin (a j)) // w.1 = i} ≃ Fin (a i) :=
    { toFun := fun w => w.property ▸ w.val.2
      invFun := fun v => ⟨⟨i,v⟩,rfl⟩
      left_inv := by
        rintro ⟨⟨j,v⟩,h⟩
        cases h
        rfl
      right_inv := fun _ => rfl }
  calc
    _ = Fintype.card {w : (Σ j : Fin 4, Fin (a j)) // w.1 = i} :=
      Fintype.card_congr (e.symm.subtypeEquiv (fun _ => Iff.rfl))
    _ = a i := by simpa using Fintype.card_congr f

private def extremalClassSizes (n : ℕ) : Fin 4 → ℕ :=
  let b := (n+3)/4
  if n%8 = 1 then ![b-3,b,b,b]
  else if n%8 = 5 then ![b,b-1,b-1,b-1]
  else ![b-1,b,b,b]

set_option maxHeartbeats 1200000 in
private theorem extremalClassSizes_spec (n : ℕ) (hn : 40 ≤ n) (hodd : n%2 = 1) :
    let a := extremalClassSizes n
    (∑ i, a i) = n ∧ (∀ i, 5 < a i ∧ a i ≤ (n+3)/4) ∧ fourClassCharge a = 2 := by
  intro a
  let b := (n+3)/4
  have hb : 8 < b := by dsimp [b]; omega
  refine ⟨?_,?_,?_⟩
  · simp only [a,extremalClassSizes,Fin.sum_univ_succ]
    split_ifs with h₁ h₅ <;> norm_num <;> omega
  · intro i
    fin_cases i <;> simp only [a,extremalClassSizes] <;> split_ifs <;> norm_num <;> omega
  · have hb₁ : 1 ≤ b := by omega
    have hb₃ : 3 ≤ b := by omega
    have hmod : n%8 = (n%16)%8 := by omega
    have hbcast : (b : ZMod 4) = (((n%16+3)/4 : ℕ) : ZMod 4) := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ _).2
      dsimp [b]
      omega
    change fourClassCharge (if n%8 = 1 then ![b-3,b,b,b]
      else if n%8 = 5 then ![b,b-1,b-1,b-1] else ![b-1,b,b,b]) = 2
    rw [hmod]
    have h16 : n%16 < 16 := Nat.mod_lt _ (by decide)
    interval_cases h : n%16 <;> first
    | omega
    | norm_num [h,fourClassCharge,Nat.cast_sub hb₁,Nat.cast_sub hb₃,hbcast] <;> decide

private def completeLeeComplex {n : ℕ} (c : Fin n → Fin 4) : Complex (Fin n) where
  graph := ⊤
  faces := ((⊤ : SimpleGraph (Fin n)).cliqueFinset 3).filter fun T =>
    (∑ v ∈ T, color (c v)) ≠ 0
  face_valid _ h := mem_cliqueFinset_iff.mp (mem_filter.mp h).1

private theorem completeLeeComplex_missing_card {n : ℕ} (c : Fin n → Fin 4)
    {u v : Fin n} (huv : u ≠ v) :
    ((completeLeeComplex c).missing u v).card ≤
      Fintype.card {w : Fin n // c w = leeCompletion (c u) (c v)} := by
  rw [← lee_class_card]
  apply card_le_card
  intro w hw
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hw
  obtain ⟨hu,hv⟩ := (Complex.mem_common (completeLeeComplex c)).mp hc
  have huw : u ≠ w := hu.ne
  have hvw : v ≠ w := hv.ne
  have hs : color (c u)+color (c v)+color (c w) = 0 := by
    by_contra h
    apply hn
    apply (Complex.mem_link (completeLeeComplex c)).mpr
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
      ⟨huv,hu,hv⟩),?_⟩
    simpa [sum_insert,huv,huw,hvw,add_assoc] using h
  have htable : ∀ i j k : Fin 4,
      color i + color j + color k = 0 ↔ k = leeCompletion i j := by decide
  exact mem_filter.mpr ⟨mem_univ _,(htable _ _ _).mp hs⟩

/-- The four residue classes give obstructions one codegree below the
forcing bound. Only odd order is needed for the obstruction itself. -/
theorem complete_exact_codegree_lower (n : ℕ) (hn : 40 ≤ n) (hodd : n%2 = 1) :
    ∃ C : Complex (Fin n), C.graph = ⊤ ∧ CompleteCodegreeAtLeast C (3*n/4-2) ∧
      ¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (edges (TypedEncoding.host C)) Q := by
  obtain ⟨hsum,hs,hcharge⟩ := extremalClassSizes_spec n hn hodd
  obtain ⟨c,hc⟩ := exists_complete_coloring n (extremalClassSizes n) hsum
  refine ⟨completeLeeComplex c,rfl,?_,?_⟩
  · intro u v huv
    have h := completeLeeComplex_missing_card c huv
    rw [hc] at h
    have hb := h.trans (hs _).2
    have he := complete_missing_add_link (completeLeeComplex c) rfl huv
    omega
  · apply no_decomposition_of_four_class_obstruction (D := 1)
    refine ⟨c,fun i => ?_,fun T ht => (mem_filter.mp ht).2,?_⟩
    · rw [hc]
      exact (hs i).1
    · have he : (completeLeeComplex c).graph.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
        ext e
        simp only [edgeFinset,Set.mem_toFinset,completeLeeComplex]
        exact @Set.mem_toFinset (Sym2 (Fin n)) (completeLeeComplex c).graph.edgeSet
          (@SimpleGraph.fintypeEdgeSet (Fin n) (completeLeeComplex c).graph inferInstance
            (fun a b => Classical.propDecidable ((completeLeeComplex c).graph.Adj a b))) e
      rw [he]
      exact (complete_lee_charge c _ hc).trans hcharge

/-- The exact minimum-codegree threshold for spanning Steiner triple systems. -/
theorem paperC_exact_sts_codegree_threshold :
    ∃ N : ℕ, ∀ n, N ≤ n → (n%6 = 1 ∨ n%6 = 3) →
      (∀ C : Complex (Fin n), C.graph = ⊤ → CompleteCodegreeAtLeast C (3*n/4-1) →
        ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (edges (TypedEncoding.host C)) Q) ∧
      (∃ C : Complex (Fin n), C.graph = ⊤ ∧ CompleteCodegreeAtLeast C (3*n/4-2) ∧
        ¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
          (edges (TypedEncoding.host C)) Q) := by
  obtain ⟨N,hN⟩ := complete_exact_codegree_upper
  refine ⟨max N 40,?_⟩
  intro n hn hmod
  exact ⟨fun C hG hc => hN n C ((Nat.le_max_left _ _).trans hn) hG hmod hc,
    complete_exact_codegree_lower n ((Nat.le_max_right _ _).trans hn) (by omega)⟩

private theorem completeLeeComplex_mem {n : ℕ} (c : Fin n → Fin 4) (T : Finset (Fin n)) :
    T ∈ (completeLeeComplex c).faces ↔
      T.card = 3 ∧ (∑ w ∈ T, color (c w)) ≠ 0 := by
  simp [completeLeeComplex,mem_cliqueFinset_iff,isNClique_iff]

private theorem complete_color_sizes_sum {n : ℕ} (c : Fin n → Fin 4) :
    (∑ i : Fin 4, Fintype.card {v : Fin n // c v = i}) = n := by
  simpa using Fintype.sum_fiberwise c (fun _ : Fin n => (1 : ℕ))

private theorem complete_color_size_bounds {n M : ℕ} (c : Fin n → Fin 4)
    (hB : ∀ i, Fintype.card {v : Fin n // c v = i} ≤ M) :
    n ≤ 4*M ∧ ∀ i, n-3*M ≤ Fintype.card {v : Fin n // c v = i} := by
  let a (i : Fin 4) := Fintype.card {v : Fin n // c v = i}
  have hsum : ∑ i, a i = n := complete_color_sizes_sum c
  constructor
  · rw [← hsum]
    exact (sum_le_sum (fun i _ => hB i)).trans (by simp)
  · intro i
    have hs := sum_erase_add (univ : Finset (Fin 4)) a (mem_univ i)
    rw [hsum] at hs
    have hh : ∑ j ∈ (univ : Finset (Fin 4)).erase i, a j ≤ 3*M := by
      apply (sum_le_sum (fun j _ => hB j)).trans
      simp
    change n-3*M ≤ a i
    omega

private theorem mem_tripleApexes_explicit {V : Type} [Fintype V] (S : Finset (Finset V))
    (u v w : V) :
    w ∈ tripleApexes S u v ↔ w ≠ u ∧ w ≠ v ∧ ({u,v,w} : Finset V) ∈ S := by
  simp [tripleApexes]

set_option maxHeartbeats 1600000 in
private theorem complete_extra_apex_bound {n M : ℕ} (C : Complex (Fin n)) (hG : C.graph = ⊤)
    (c : Fin n → Fin 4) (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (hB : ∀ i, n-3*M ≤ Fintype.card {v : Fin n // c v = i})
    (hM : ∀ u v, u ≠ v → (C.missing u v).card ≤ M)
    {u v : Fin n} (huv : u ≠ v) :
    (tripleApexes ((completeLeeComplex c).faces \ C.faces) u v).card ≤ 4*M+2-n := by
  let k := leeCompletion (c u) (c v)
  let X : Finset (Fin n) := univ.filter (fun w => c w = k)
  let bad := X \ {u,v}
  let extra := tripleApexes ((completeLeeComplex c).faces \ C.faces) u v
  have hapex (w : Fin n) : w ∈ extra ↔
      w ≠ u ∧ w ≠ v ∧ ({u,v,w} : Finset (Fin n)) ∈ ((completeLeeComplex c).faces \ C.faces) := by
    have hh := mem_tripleApexes_explicit ((completeLeeComplex c).faces \ C.faces) u v w
    have he : (fun a b : Fin n => Classical.propDecidable (a=b)) = instDecidableEqFin n :=
      Subsingleton.elim _ _
    rw [he] at hh
    exact hh
  have hc (w : Fin n) : color (c u)+color (c v)+color (c w) = 0 ↔ c w = k := by
    have htable : ∀ i j k : Fin 4,
        color i + color j + color k = 0 ↔ k = leeCompletion i j := by decide
    exact htable _ _ _
  have hmiss (w : Fin n) (hwu : w ≠ u) (hwv : w ≠ v)
      (hT : ({u,v,w} : Finset (Fin n)) ∉ C.faces) : w ∈ C.missing u v :=
    mem_sdiff.mpr ⟨C.mem_common.mpr ⟨by simpa [hG] using hwu.symm,
      by simpa [hG] using hwv.symm⟩,fun hl => hT (C.mem_link.mp hl)⟩
  have hbad : bad ⊆ C.missing u v := by
    intro w hw
    obtain ⟨hwX,hwP⟩ := mem_sdiff.mp hw
    have hwc : c w = k := (mem_filter.mp hwX).2
    have hwne : w ≠ u ∧ w ≠ v := by simpa using hwP
    apply hmiss w hwne.1 hwne.2
    intro hT
    apply hface _ hT
    simpa [sum_insert,huv,hwne.1.symm,hwne.2.symm,add_assoc] using (hc w).mpr hwc
  have hextra : extra ⊆ C.missing u v := by
    intro w hw
    obtain ⟨hwu,hwv,hT⟩ := (hapex w).mp hw
    exact hmiss w hwu hwv (mem_sdiff.mp hT).2
  have hdis : Disjoint bad extra := by
    apply Finset.disjoint_left.mpr
    intro w hb he
    have hwc : c w = k := (mem_filter.mp (mem_sdiff.mp hb).1).2
    obtain ⟨hwu,hwv,hT⟩ := (hapex w).mp he
    have h := ((completeLeeComplex_mem c _).mp (mem_sdiff.mp hT).1).2
    apply h
    simpa [sum_insert,huv,hwu.symm,hwv.symm,add_assoc] using (hc w).mpr hwc
  have hsum := (card_le_card (union_subset hbad hextra)).trans (hM u v huv)
  rw [card_union_of_disjoint hdis] at hsum
  have hlower : n-3*M ≤ X.card := by
    rw [show X.card = _ from lee_class_card c k]
    exact hB k
  have htwo : X.card ≤ bad.card+2 := by
    simpa [bad,card_pair huv] using
      (card_le_card_sdiff_add_card (s := X) (t := ({u,v} : Finset (Fin n))))
  change extra.card ≤ 4*M+2-n
  omega

/-- The additional forbidden faces are counted once at each of
their three unordered pairs. -/
private theorem complete_extra_face_bound {n M : ℕ} (C : Complex (Fin n)) (hG : C.graph = ⊤)
    (c : Fin n → Fin 4) (hface : ∀ T ∈ C.faces, (∑ w ∈ T, color (c w)) ≠ 0)
    (hB : ∀ i, n-3*M ≤ Fintype.card {v : Fin n // c v = i})
    (hM : ∀ u v, u ≠ v → (C.missing u v).card ≤ M) :
    ((completeLeeComplex c).faces \ C.faces).card ≤ n.choose 2 * (4*M+2-n)/3 := by
  let Y := (completeLeeComplex c).faces \ C.faces
  let B := 4*M+2-n
  have hY (T : Finset (Fin n)) (hT : T ∈ Y) : (⊤ : SimpleGraph (Fin n)).IsNClique 3 T :=
    (completeLeeComplex c).face_valid T (mem_sdiff.mp hT).1
  have hint := triangle_incidence_sum (⊤ : SimpleGraph (Fin n)) Y
    (fun T hT => (hY T hT).card_eq)
  have hlhs : (∑ T ∈ Y, (presentTripleEdges (⊤ : SimpleGraph (Fin n)) T).card) = 3*Y.card := by
    calc
      _ = ∑ _T ∈ Y, (3 : ℕ) :=
        sum_congr rfl fun T hT => card_presentTripleEdges_of_clique _ (hY T hT)
      _ = _ := by simp [mul_comm]
  have hint' : 3*Y.card =
      ∑ u : Fin n, ∑ v : Fin n, if u < v then (tripleApexes Y u v).card else 0 := by
    rw [hlhs] at hint
    calc
      _ = _ := hint
      _ = _ := by
        refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
        by_cases huv : u < v
        · have ha : (⊤ : SimpleGraph (Fin n)).Adj u v := huv.ne
          simp [huv,ha]
        · simp [huv]
  have hrhs :
      (∑ u : Fin n, ∑ v : Fin n, if u < v then (tripleApexes Y u v).card else 0) ≤ n.choose 2 * B := by
    calc
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, if u < v then B else 0 := by
        refine sum_le_sum (fun u _ => sum_le_sum (fun v _ => ?_))
        by_cases h : u < v
        · simpa [h] using complete_extra_apex_bound C hG c hface hB hM h.ne
        · simp [h]
      _ = _ := by
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p.1 < p.2 then B else 0),
          ← sum_filter,sum_const,nsmul_eq_mul]
        rw [Fintype.card_product_filter_lt,Fintype.card_fin]
        rfl
  have hh := hint'.le.trans hrhs
  change Y.card ≤ n.choose 2 * B / 3
  omega

/-- The exact cost for changing the color of a set of vertices is
bounded by the number of triples incident to that set. -/
private theorem complete_recolor_face_bound {n : ℕ} (c b : Fin n → Fin 4) :
    ((completeLeeComplex c).faces ∆ (completeLeeComplex b).faces).card ≤
      (univ.filter fun u => b u ≠ c u).card * (n-1).choose 2 := by
  let S := (univ : Finset (Fin n)).filter fun u => b u ≠ c u
  let atVertex (u : Fin n) := ((univ : Finset (Fin n)).powersetCard 3).filter
    (fun T => ({u} : Finset (Fin n)) ⊆ T)
  have hcount (u : Fin n) : (atVertex u).card = (n-1).choose 2 := by
    simpa [atVertex] using card_filter_powersetCard_subset ({u} : Finset (Fin n))
      univ 3 (subset_univ _) (by simp)
  have hsub : ((completeLeeComplex c).faces ∆ (completeLeeComplex b).faces) ⊆ S.biUnion atVertex := by
    intro T hT
    obtain ⟨hsize,hne⟩ : T.card = 3 ∧
        ¬ (T ∈ (completeLeeComplex c).faces ↔ T ∈ (completeLeeComplex b).faces) := by
      rcases mem_symmDiff.mp hT with h | h
      · exact ⟨((completeLeeComplex_mem c T).mp h.1).1,fun he => h.2 (he.mp h.1)⟩
      · exact ⟨((completeLeeComplex_mem b T).mp h.1).1,fun he => h.2 (he.mpr h.1)⟩
    obtain ⟨u,hu,hchange⟩ : ∃ u ∈ T, b u ≠ c u := by
      by_contra h
      apply hne
      have he : (∑ v ∈ T, color (b v)) = ∑ v ∈ T, color (c v) := by
        apply sum_congr rfl
        intro v hv
        exact congrArg color (not_not.mp fun hn => h ⟨v,hv,hn⟩)
      rw [completeLeeComplex_mem,completeLeeComplex_mem,he]
    exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hchange⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hsize⟩,
       singleton_subset_iff.mpr hu⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul S atVertex _ (fun u _ => (hcount u).le))

/-- For a complete host that has no Steiner triple system, bound the
distance to an extremal Lee construction on the original vertex set. -/
theorem paperC_complete_sts_face_stability :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Complex (Fin n)) (M : ℕ),
      N ≤ n → C.graph = ⊤ → (n%6 = 1 ∨ n%6 = 3) →
      200*M ≤ 51*n → (∀ u v, u ≠ v → (C.missing u v).card ≤ M) →
      (¬ ∃ Q, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C)
        (edges (TypedEncoding.host C)) Q) →
      ∃ H : Complex (Fin n), H.graph = ⊤ ∧ CompleteCodegreeAtLeast H (3*n/4-2) ∧
        (¬ ∃ Q, IsDecomposition (TypedEncoding.host H) (TypedEncoding.types H)
          (edges (TypedEncoding.host H)) Q) ∧
        (C.faces ∆ H.faces).card ≤ n.choose 2 * (4*M+2-n)/3 + (4*M-n)*(n-1).choose 2 := by
  obtain ⟨N,h200,hN⟩ := complete_lee_obstruction
  refine ⟨N,?_⟩
  intro n C M hn hG hmod hm hmissing hno
  obtain ⟨c,hB,hface,_⟩ := hN n C M hn hG hmod hm hmissing hno
  obtain ⟨hmass,hlo⟩ := complete_color_size_bounds c hB
  obtain ⟨hsum,hs,hcharge⟩ := extremalClassSizes_spec n
    (by omega : 40 ≤ n) (by omega : n%2 = 1)
  let a := extremalClassSizes n
  obtain ⟨b,hb,hchanges⟩ := balance_cells (univ : Finset (Fin n)) c a (by simpa [a] using hsum.symm)
  have hc : ∀ i, Fintype.card {v : Fin n // b v = i} = a i := by
    intro i
    rw [← lee_class_card]
    exact hb i
  have hbM (i : Fin 4) : a i ≤ M := (hs i).2.trans (by omega)
  have hsumMoves :
      (∑ i, ((univ.filter fun v => c v = i).card - a i)) ≤ 4*M-n := by
    calc
      _ ≤ ∑ i, (M - a i) := by
        apply sum_le_sum
        intro i _
        exact Nat.sub_le_sub_right ((lee_class_card c i).le.trans (hB i)) _
      _ = _ := by
        have hh : (∑ i, (M-a i+a i)) = 4*M := by
          simp only [Nat.sub_add_cancel (hbM _),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          rfl
        rw [sum_add_distrib,show (∑ i,a i) = n from hsum] at hh
        omega
  let H := completeLeeComplex b
  let R := completeLeeComplex c
  have hsubset : C.faces ⊆ R.faces := fun T ht =>
    (completeLeeComplex_mem c T).mpr ⟨(C.face_valid T ht).card_eq,hface T ht⟩
  refine ⟨H,rfl,?_,?_,?_⟩
  · intro u v huv
    have he := complete_missing_add_link H rfl huv
    have hb := completeLeeComplex_missing_card b huv
    rw [hc] at hb
    have hh := hb.trans (hs _).2
    change ((completeLeeComplex b).missing u v).card + (H.link u v).card = n-2 at he
    change _ ≤ (H.link u v).card
    omega
  · apply no_decomposition_of_four_class_obstruction (D := 1)
    refine ⟨b,?_,fun T ht => ((completeLeeComplex_mem b T).mp ht).2,?_⟩
    · intro i
      rw [hc i]
      exact (hs i).1
    · have he : H.graph.edgeFinset = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
        ext e
        simp only [edgeFinset,Set.mem_toFinset,H,completeLeeComplex]
      rw [he]
      exact (complete_lee_charge b _ hc).trans hcharge
  · have hdiff : C.faces ∆ H.faces ⊆ (R.faces \ C.faces) ∪ (R.faces ∆ H.faces) := by
      intro T ht
      simp only [mem_symmDiff,mem_union,mem_sdiff] at ht ⊢
      have himp : T ∈ C.faces → T ∈ R.faces := fun ht => hsubset ht
      tauto
    exact (card_le_card hdiff).trans (card_union_le _ _ |>.trans
      (Nat.add_le_add (complete_extra_face_bound C hG c hface hlo hmissing)
        ((complete_recolor_face_bound c b).trans
          (Nat.mul_le_mul_right _ (hchanges.trans hsumMoves)))))

#print axioms complete_lee_obstruction
#print axioms complete_exact_codegree_upper
#print axioms complete_exact_codegree_lower
#print axioms paperC_exact_sts_codegree_threshold
#print axioms paperC_complete_sts_face_stability

end
end DLP.PaperC
