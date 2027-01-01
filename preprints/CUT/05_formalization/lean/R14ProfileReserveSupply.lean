module

public import R14CataloguePreparation
public import R14RefinedPhysicalReserve

@[expose] public section

namespace DLP.Round14
open Finset SimpleGraph TypedTriangle Round11

noncomputable section
open Classical

/-- Install the R14 physical reserve using the numerical input of
R11. Both fixed-density and power-scale reserves use this construction. -/
theorem physical_reserve_at_routing_scale :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ L N : ℕ, 0 < L ∧
    ∀ (n : ℕ) (C : Complex (Fin n)) {d₁ d₂ : ℝ}, N ≤ n → 54*10^9 ≤ n →
      C.Dense d₁ d₂ → 0 ≤ d₁ → 0 ≤ d₂ → 637*d₁+500*d₂ ≤ 137 →
      ∃ P : SimpleGraph (Fin n),
        (∀ v, (P.neighborFinset v).card ≤ 103854^2) ∧
        ∀ X ⊆ C.graph.edgeFinset \ P.edgeFinset, ∀ Dx : ℝ,
          (∀ v, ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ Dx) →
          let D := ⌈Dx⌉₊
          let R := M*D
          let d := D+103854^2
          let a := d+30000*(M+1)*(d+R+1)
          1 ≤ a → 1 ≤ ε*n → Dx ≤ (n : ℝ)/M →
          (M : ℝ)*max Dx (RefinedAbsorption.Original2024.budget n 2) ≤ R →
          100000*((M : ℝ)+1)*((d : ℝ)+R+1) ≤ (n : ℝ)/100 →
          L*a ≤ n →
          ∃ A : Finset (Sym2 (Fin n)), Disjoint A X ∧ A ⊆ edges (TypedEncoding.host C) ∧
            (∀ v, ((X ∪ A).filter (fun e => v ∈ e)).card ≤ L*a) ∧
            ∀ R ⊆ X, IsPhysical (TypedEncoding.host C) (TypedEncoding.types C) R →
              ∃ F, IsDecomposition (TypedEncoding.host C) (TypedEncoding.types C) (A ∪ R) F := by
  obtain ⟨M,hM,ε,hε,hOmni⟩ := ordinary_omni_on_dlp_skeleton
  obtain ⟨L,Nl,hL,hInstall⟩ := physical_reserve_from_refined_selector (M+4)
  let w₀ : ℕ := 103854^2
  refine ⟨M,hM,ε,hε,L,Nl,hL,?_⟩
  intro n C d₁ d₂ hnL hnO hd hd₁ hd₂ hreg
  have hOrdEq : C.order = (n : ℝ) := by simp [Complex.order]
  have hOrd : (54*10^9 : ℝ) ≤ C.order := by
    rw [hOrdEq]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (show ((54*10^9 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast hnO)
  have hOrd₀ : 0 < C.order := by linarith
  have hinst : instDecidableEqFin n = (fun a b : Fin n => Classical.propDecidable (a = b)) :=
    Subsingleton.elim _ _
  have hd' : @Complex.Dense (Fin n) _ (fun a b => Classical.propDecidable (a = b)) C d₁ d₂ :=
    hinst ▸ hd
  obtain ⟨G,hGC,hGsize,hSW⟩ := choose_protected_catalogue_switch C hd' hd₂ hreg hOrd
  let P := SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))
  letI : DecidableRel P.Adj := fun a b => Classical.propDecidable (P.Adj a b)
  have hLoop (U : Finset (Sym2 (Fin n))) (hU : U ⊆ C.graph.edgeFinset) (e) (he : e ∈ U) :
      ¬e.IsDiag := C.graph.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hU he))
  have hP (i : Fintype P.edgeSet) : @SimpleGraph.edgeFinset (Fin n) P i = G := by
    ext e
    rw [@SimpleGraph.mem_edgeFinset (Fin n) P e i]
    change e ∈ (SimpleGraph.fromEdgeSet (G : Set (Sym2 (Fin n)))).edgeSet ↔ _
    rw [edgeSet_fromEdgeSet,Set.mem_sdiff,Finset.mem_coe,Sym2.mem_diagSet]
    exact ⟨And.left,fun he => ⟨he,hLoop G hGC e he⟩⟩
  have hPdeg (v : Fin n) : (P.neighborFinset v).card ≤ w₀ := by
    have hInc := protected_incidence_count P v
    rw [← hinst] at hInc
    rw [← hInc,hP]
    exact (card_le_card (filter_subset _ _)).trans hGsize
  refine ⟨P,hPdeg,?_⟩
  intro X hX Dx hXdeg D R d a ha₀ hεn hFit hB hSmall hLa
  have hXC : X ⊆ C.graph.edgeFinset := fun e he => (mem_sdiff.mp (hX he)).1
  have hXG : Disjoint X G := by
    apply Finset.disjoint_left.mpr
    intro e he heG
    exact (mem_sdiff.mp (hX he)).2 (by rwa [hP])
  let P' := protectEdges P X
  letI : DecidableRel P'.Adj := fun a b => Classical.propDecidable (P'.Adj a b)
  have hPE : P'.edgeFinset = G ∪ X := by
    change (protectEdges P X).edgeFinset = _
    rw [protectEdges_edgeFinset_eq P X (hLoop X hXC),hP] <;> ext e <;> simp only [mem_union]
  have hXD (v : Fin n) : (X.filter (fun e => v ∈ e)).card ≤ D := by
    have hh := hXdeg v
    have hh' : ((X.filter (fun e => v ∈ e)).card : ℝ) ≤ (D : ℝ) := hh.trans (Nat.le_ceil _)
    exact_mod_cast hh'
  have hP'deg (v : Fin n) : (P'.neighborFinset v).card ≤ d := by
    have hInc := protected_incidence_count P' v
    rw [← hinst] at hInc
    rw [← hInc,hPE,filter_union]
    have hGd : (G.filter (fun e => v ∈ e)).card ≤ w₀ :=
      (card_le_card (filter_subset _ _)).trans hGsize
    exact (card_union_le _ _).trans ((Nat.add_le_add hGd (hXD v)).trans_eq (Nat.add_comm _ _))
  have hd₁' : 637*d₁ ≤ 137 := by linarith
  obtain ⟨O,W,hOP,hOC,hODeg,hW,hM',hSelect⟩ := hOmni n C hOrd₀ hd.degree hd₁' P'
    X d R Dx (by rw [hPE]; exact subset_union_right) hXC hP'deg
    hXdeg hFit hεn hB (by rwa [hOrdEq])
  rw [hPE] at hOP
  have hSep : Disjoint (O ∪ X) G :=
    disjoint_union_left.mpr ⟨hOP.mono_right subset_union_left,hXG⟩
  have hOX : Disjoint (O ∪ G) X :=
    disjoint_union_left.mpr ⟨hOP.mono_right subset_union_right,hXG.symm⟩
  have hOXC := hOX
  have hSepC := hSep
  have hAvoidC := hOP.mono_right (show X ⊆ G ∪ X from subset_union_right)
  have hSupportC : O ∪ X ⊆ C.graph.edgeFinset := union_subset hOC hXC
  rw [hinst] at hOXC hSepC hW hSelect hSupportC
  obtain ⟨W',hW',hM'',hSel⟩ := fix_ordinary_catalogue_parity C hd' hd₁ hd₂ hreg hOrd W X O G
    hSW hAvoidC hSepC hSupportC (M+2) hW hM' hSelect
  let P'' := protectEdges P' O
  letI : DecidableRel P''.Adj := fun a b => Classical.propDecidable (P''.Adj a b)
  have hP'' : P''.edgeFinset = (O ∪ G) ∪ X := by
    change (protectEdges P' O).edgeFinset = _
    rw [protectEdges_edgeFinset_eq P' O (hLoop O hOC),hPE]
    ext e
    simp only [mem_union]
    tauto
  have hP''deg (v : Fin n) : (P''.neighborFinset v).card ≤ a := by
    have hInc := protected_incidence_count P'' v
    rw [← hinst] at hInc
    rw [← hInc,hP'',filter_union,filter_union]
    have hGCd := (card_le_card (filter_subset (fun e : Sym2 (Fin n) => v ∈ e) G)).trans hGsize
    calc
      _ ≤ ((O.filter (fun e => v ∈ e)).card+(G.filter (fun e => v ∈ e)).card)+
          (X.filter (fun e => v ∈ e)).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      _ ≤ _ := by
        have ha := Nat.add_le_add (Nat.add_le_add (hODeg v) hGCd) (hXD v)
        change (O.filter (fun e => v ∈ e)).card + _ + _ ≤ d+30000*(M+1)*(d+R+1)
        dsimp only [d] at ha ⊢
        omega
  have hnL' : Nl ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hnL
  let O' : Finset (Sym2 (Fin n)) :=
    letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
    O ∪ G
  have hP''C := hP''
  rw [hinst] at hP''C
  obtain ⟨A,hAX,hA,hDegree,hModes⟩ := hInstall C hnL' hd' hd₁ hd₂ hreg P'' a W' X O'
    ha₀ (by simpa only [Fintype.card_fin] using hLa) hP''deg
    (by
      rw [hP''C]
      letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
      exact subset_union_right)
    (by
      rw [hP''C]
      letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
      exact subset_union_left)
    hOXC
    (fun T hT => ⟨(hW' T hT).1,by rw [hP''C]; exact (hW' T hT).2⟩) (by simpa only [Nat.add_assoc] using hM'') hSel
  rw [← hinst] at hDegree hModes
  exact ⟨A,hAX,hA,hDegree,hModes⟩

end
end DLP.Round14

#print axioms DLP.Round14.physical_reserve_at_routing_scale