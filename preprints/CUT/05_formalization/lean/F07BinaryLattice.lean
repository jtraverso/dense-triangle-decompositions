module

public import R15TreeIncidence
public import DLP.Complex

@[expose] public section

namespace DLP.Round15
open Finset SimpleGraph

noncomputable section
open Classical

variable {V : Type*} [Fintype V]

def signedEdgeDegree (f : Sym2 V → ℤ) (v : V) : ℤ :=
  ∑ e, if v ∈ e then f e else 0

def OrdinaryArithmetic (G : SimpleGraph V) (f : Sym2 V → ℤ) : Prop :=
  (∀ e ∉ G.edgeSet, f e = 0) ∧
    (∀ v, Even (signedEdgeDegree f v)) ∧ (3 : ℤ) ∣ ∑ e, f e

def binaryObstructionSignature (f : Sym2 V → ℤ) :
    (V → ZMod 2) × (Sym2 V → ZMod 2) :=
  (fun v => ((signedEdgeDegree f v / 2 : ℤ) : ZMod 2), fun e => (f e : ZMod 2))

private theorem signedEdgeDegree_double (f : Sym2 V → ℤ) (v : V) :
    signedEdgeDegree (2 • f) v = 2*signedEdgeDegree f v := by
  unfold signedEdgeDegree
  rw [mul_sum]
  exact sum_congr rfl (fun e _ => by split <;> simp [two_mul])

private theorem signedEdgeDegree_sub (f h : Sym2 V → ℤ) (v : V) :
    signedEdgeDegree (f-h) v = signedEdgeDegree f v-signedEdgeDegree h v := by
  unfold signedEdgeDegree
  rw [← sum_sub_distrib (fun e => if v ∈ e then f e else 0)
    (fun e => if v ∈ e then h e else 0)]
  exact sum_congr rfl (fun e _ => by split <;> simp)

/-- F07's binary map detects exactly twice the ordinary divisibility
lattice, including the vertex half-degree coordinates. -/
theorem binaryObstructionSignature_kernel {G : SimpleGraph V}
    (f : Sym2 V → ℤ) (hf : OrdinaryArithmetic G f) :
    binaryObstructionSignature f = 0 ↔
      ∃ g : Sym2 V → ℤ, OrdinaryArithmetic G g ∧ f = 2 • g := by
  constructor
  · intro hz
    let g (e : Sym2 V) := f e / 2
    have hhalf (e) : (2 : ℤ)*g e = f e := by
      have he := congrFun (congrArg Prod.snd hz) e
      change (f e : ZMod 2) = 0 at he
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (f e) 2).mp he
      dsimp only [g]
      omega
    have hfg : f = 2 • g := by
      funext e
      exact (by simpa [two_nsmul, two_mul] using (hhalf e).symm)
    refine ⟨g, ⟨fun e he => ?_, fun v => ?_, ?_⟩, hfg⟩
    · have he0 := hf.1 e he
      have hh := hhalf e
      omega
    · have hv := congrFun (congrArg Prod.fst hz) v
      change ((signedEdgeDegree f v / 2 : ℤ) : ZMod 2) = 0 at hv
      rw [hfg,signedEdgeDegree_double] at hv
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*signedEdgeDegree g v/2) 2).mp hv
      rw [even_iff_two_dvd]
      omega
    · have he := hf.2.2
      have hsum : (∑ e, f e) = (2 : ℤ)*∑ e, g e := by
        rw [mul_sum]
        exact sum_congr rfl (fun e _ => (hhalf e).symm)
      rw [hsum] at he
      omega
  · rintro ⟨g,hg,rfl⟩
    apply Prod.ext
    · funext v
      change ((signedEdgeDegree (2 • g) v / 2 : ℤ) : ZMod 2) = 0
      rw [signedEdgeDegree_double]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
      have hv := even_iff_two_dvd.mp (hg.2.1 v)
      omega
    · funext e
      change (((2 • g) e : ℤ) : ZMod 2) = 0
      calc
        _ = (2 : ZMod 2)*(g e : ZMod 2) := by simp [two_mul]
        _ = 0 := by rw [show (2 : ZMod 2) = 0 by decide,zero_mul]

/-- The algebraic recognition step for a permitted incidence subgroup
containing twice the ordinary lattice. Its geometric input is kept explicit. -/
theorem binary_compatibility_of_two_saturation {G : SimpleGraph V}
    (L : AddSubgroup (Sym2 V → ℤ))
    (hL : ∀ h ∈ L, OrdinaryArithmetic G h)
    (h₂ : ∀ g, OrdinaryArithmetic G g → 2 • g ∈ L)
    (f : Sym2 V → ℤ) (hf : OrdinaryArithmetic G f) :
    f ∈ L ↔ ∃ h ∈ L, binaryObstructionSignature f = binaryObstructionSignature h := by
  refine ⟨fun h => ⟨f,h,rfl⟩,?_⟩
  rintro ⟨h,hh,hs⟩
  have hB := hL h hh
  have hr : OrdinaryArithmetic G (f-h) := by
    refine ⟨fun e he => ?_, fun v => ?_, ?_⟩
    · change f e-h e = 0
      rw [hf.1 e he,hB.1 e he,sub_self]
    · rw [signedEdgeDegree_sub,even_iff_two_dvd]
      exact dvd_sub (even_iff_two_dvd.mp (hf.2.1 v)) (even_iff_two_dvd.mp (hB.2.1 v))
    · change (3 : ℤ) ∣ ∑ e, (f e-h e)
      rw [sum_sub_distrib f h]
      exact dvd_sub hf.2.2 hB.2.2
  have hz : binaryObstructionSignature (f-h) = 0 := by
    apply Prod.ext
    · funext v
      have hv := congrFun (congrArg Prod.fst hs) v
      change ((signedEdgeDegree f v / 2 : ℤ) : ZMod 2) =
        ((signedEdgeDegree h v / 2 : ℤ) : ZMod 2) at hv
      change ((signedEdgeDegree (f-h) v / 2 : ℤ) : ZMod 2) = 0
      rw [signedEdgeDegree_sub]
      have h₁ := even_iff_two_dvd.mp (hf.2.1 v)
      have h₂' := even_iff_two_dvd.mp (hB.2.1 v)
      have heq : (signedEdgeDegree f v-signedEdgeDegree h v)/2 =
          signedEdgeDegree f v/2-signedEdgeDegree h v/2 := by omega
      rw [heq,Int.cast_sub,hv,sub_self]
    · funext e
      have he := congrFun (congrArg Prod.snd hs) e
      change (f e : ZMod 2) = (h e : ZMod 2) at he
      change ((f e-h e : ℤ) : ZMod 2) = 0
      rw [Int.cast_sub,he,sub_self]
  obtain ⟨g,hg,hg'⟩ := (binaryObstructionSignature_kernel (f-h) hr).mp hz
  have hsum := L.add_mem (hg'.symm ▸ h₂ g hg) hh
  rwa [sub_add_cancel] at hsum

end
end DLP.Round15

#print axioms DLP.Round15.binaryObstructionSignature_kernel
#print axioms DLP.Round15.binary_compatibility_of_two_saturation
