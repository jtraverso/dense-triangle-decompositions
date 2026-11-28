module

public import R10BoundedDemand
public import DLP.CompleteSeedSharp
public import DLP.TypedEncoding
public import R10GibbsOptimum

@[expose] public section

noncomputable section
namespace DLP.R10
open Finset Classical SimpleGraph TypedTriangle ComplexIncidence OptimizedAnalytic

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev UnorderedEdge (C : Complex V) := ↥C.graph.edgeFinset

/-- One row per physical edge and one column per permitted face. -/
def unorderedMatrix (C : Complex V) : Matrix (UnorderedEdge C) (Face C) ℝ :=
  fun e t => if e.val ∈ triEdges t.val then 1 else 0

theorem unordered_load (C : Complex V) (w : Face C → ℝ) (e : Edge C) :
    (∑ t, unorderedMatrix C ⟨s(e.val.1,e.val.2), mem_edgeFinset.mpr e.property⟩ t * w t) =
        Incidence.load (incidence C) w e := by
  have hne : e.val.1 ≠ e.val.2 := e.property.ne
  unfold Incidence.load
  apply sum_congr rfl
  intro t _
  have ht : s(e.val.1,e.val.2) ∈ triEdges t.val ↔ incidence C e t := by
    rw [mem_triEdges]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,hne⟩⟩
  by_cases h : incidence C e t
  · simp [unorderedMatrix, ht.mpr h, h]
  · simp [unorderedMatrix, not_imp_not.mpr ht.mp h, h]

omit [DecidableEq V] in
private theorem exists_orientation (C : Complex V) (e : UnorderedEdge C) :
    ∃ a : Edge C, s(a.val.1,a.val.2) = e.val := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ u v => exact ⟨⟨(u,v), mem_edgeFinset.mp he⟩,rfl⟩

theorem unordered_column_nonempty (C : Complex V) (t : Face C) :
    ∃ e, unorderedMatrix C e t = 1 := by
  obtain ⟨e,he⟩ := column_nonempty C t
  refine ⟨⟨s(e.val.1,e.val.2), mem_edgeFinset.mpr e.property⟩, ?_⟩
  have h : s(e.val.1,e.val.2) ∈ triEdges t.val :=
    mem_triEdges.mpr ⟨he.1,he.2,e.property.ne⟩
  simp [unorderedMatrix,h]

/-- The symmetric repair theorem supplies arbitrary signed loads on the
unordered rows. -/
theorem unordered_signed_repair (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hregion : d₁/alpha+d₂/beta ≤ 1-σ)
    (z : UnorderedEdge C → ℝ) (hz : ∀ e, |z e| ≤ 1) :
    ∃ w : Face C → ℝ, (∀ t, |w t| ≤ 120/(σ^2 * (Fintype.card V : ℝ))) ∧
      ∀ e, (∑ t, unorderedMatrix C e t * w t) = z e := by
  let b (e : Sym2 V) := if h : e ∈ C.graph.edgeFinset then z ⟨e,h⟩ else 0
  have hb (u v : V) (huv : C.graph.Adj u v) : |b s(u,v)| ≤ 1 := by
    have he : s(u,v) ∈ C.graph.edgeFinset := mem_edgeFinset.mpr huv
    simpa only [b, dite_eq_left he] using hz ⟨s(u,v),he⟩
  obtain ⟨w,hw,hl⟩ := signed_repair_of_density C hC h₁ h₂ hσ hσ1 hn hregion b hb
  refine ⟨w,hw,fun e => ?_⟩
  obtain ⟨a,ha⟩ := exists_orientation C e
  have he : (⟨s(a.val.1,a.val.2),mem_edgeFinset.mpr a.property⟩ : UnorderedEdge C) = e :=
    Subtype.ext ha
  rw [← he,unordered_load,hl]
  exact dite_eq_left (mem_edgeFinset.mpr a.property)

/-- The optimized DLP domain supplies a unique positive entropy optimum
with potentials on the physical edges. -/
theorem unordered_gibbs_optimum (C : Complex V) {d₁ d₂ σ : ℝ}
    (hC : C.Dense d₁ d₂) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hn : 0 < Fintype.card V) (hregion : d₁/alpha+d₂/beta ≤ 1-σ) :
    ∃! x : Face C → ℝ, (∀ t, 0 < x t) ∧ (∀ e, ∑ t, unorderedMatrix C e t * x t = 1) ∧
      (∀ y : Face C → ℝ, (∀ t, 0 ≤ y t) → (∀ e, ∑ t, unorderedMatrix C e t * y t = 1) →
        (∑ t, Real.negMulLog (y t)) ≤ ∑ t, Real.negMulLog (x t)) ∧
      ∃ p : UnorderedEdge C → ℝ, ∀ t, Real.log (x t)+1 = ∑ e, unorderedMatrix C e t*p e := by
  obtain ⟨w,_,_,hw,hl⟩ := Optimized.exists_diffuse_fractional_weights
    C hC h₁ h₂ hσ hσ1 hn hregion
  refine existsUnique_gibbs_entropy_maximizer (unorderedMatrix C)
    (fun e t => by unfold unorderedMatrix; split <;> norm_num)
    (unordered_column_nonempty C) (fun t => w t.val)
    (fun t => ?_) (fun e => ?_)
  · have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
    exact (by positivity : 0 < 1/((9/σ)*(Fintype.card V : ℝ))).trans_le (hw t.val t.property).1
  · obtain ⟨a,ha⟩ := exists_orientation C e
    have he : (⟨s(a.val.1,a.val.2),mem_edgeFinset.mpr a.property⟩ : UnorderedEdge C) = e :=
      Subtype.ext ha
    rw [← he, unordered_load, load_eq_sum_faces]
    exact hl a.val.1 a.val.2 a.property

end DLP.R10

#print axioms DLP.R10.unordered_load
#print axioms DLP.R10.unordered_signed_repair
#print axioms DLP.R10.unordered_gibbs_optimum
