import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

namespace DLP.PaperC

/-- Integer correction caps at the ambient order. A comparison order
places both sides of a pair under the same cap. The scalar M controls
the fraction of edits and is chosen before the order n. -/
theorem reserve_repair_caps (n m N k M : ℕ)
    (hk : 0 < k) (hM : k ≤ M) (hm : m ≤ n) (hN : N ≤ n)
    (hLarge : 256*k*M^3 ≤ n) :
    ∃ a u r v : ℕ, 0 < a ∧ a = n/(256*k*M^3) ∧
      a + k*u ≤ r ∧ N*a < (v+1)*u ∧
      (2*v) + k*u ≤ 4*v ∧
      m*r < (v+1-k)*(v+1) ∧ k*r+v < 2*v ∧
      u+r ≤ 2*v ∧ a+v ≤ 2*v ∧ v*M ≤ n := by
  let d := 256*k*M^3
  let a := n/d
  let u := 4*M*a
  let r := 8*k*M*a
  let v := 256*k*M^2*a
  have hMp : 0 < M := hk.trans_le hM
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : 0 < a := Nat.div_pos hLarge hd
  have hVM : v*M = d*a := by dsimp [v,d]; ring
  have hdLower : d*a ≤ n := by
    have h := Nat.mod_add_div n d
    change n%d + d*a = n at h
    omega
  have hnat : n < 2*d*a := by
    have h := Nat.mod_add_div n d
    change n%d + d*a = n at h
    have hg := Nat.mod_lt n hd
    have hh : d ≤ d*a := by simpa using Nat.mul_le_mul_left d ha
    nlinarith only [h,hg,hh]
  have hKMa : 0 < k*M^2*a := by positivity
  have hu : u ≤ r := by
    have h : 1 ≤ k := hk
    dsimp [u,r]
    nlinarith only [Nat.mul_le_mul_right (M*a) h, show 0 ≤ M*a from Nat.zero_le _]
  have hRaw : a + k*u ≤ r := by
    have h : a ≤ k*M*a := by
      simpa using Nat.mul_le_mul_right a (show 0 < k*M from by positivity)
    dsimp [u,r]
    nlinarith only [h]
  have hRow : r ≤ v := by
    have h : 1 ≤ M := hMp
    have h' := Nat.mul_le_mul_right (k*M*a) h
    dsimp [r,v]
    nlinarith only [h',show 0 ≤ k*M*a from Nat.zero_le _]
  have hRowStrong : k*r < v := by
    have h := Nat.mul_le_mul_right (k*M*a) hM
    dsimp [r,v]
    nlinarith only [h,hKMa]
  have hK : 2*k ≤ v := by
    have h : 0 < M^2*a := by positivity
    have h' := Nat.mul_le_mul_left k h
    dsimp [v]
    nlinarith only [h',hk]
  have hPrep : N*a < (v+1)*u := calc
    _ ≤ n*a := Nat.mul_le_mul_right _ hN
    _ < (2*d*a)*a := Nat.mul_lt_mul_of_pos_right hnat ha
    _ ≤ (v+1)*u := by
      have h := Nat.zero_le (M*a)
      dsimp [v,u,d]
      have hp : 0 ≤ k*M^3*a^2 := Nat.zero_le _
      nlinarith only [h,hp]
  have hFinal : m*r < (v+1-k)*(v+1) := by
    have hMv : v ≤ 2*(v+1-k) := by omega
    have he : 2*m*r < v*v := calc
      _ ≤ 2*n*r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hm)
      _ < 2*(2*d*a)*r := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hnat (by decide)) (by
        dsimp [r]
        positivity)
      _ ≤ _ := by
        have h := Nat.zero_le (k^2*M^4*a^2)
        dsimp [r,v,d]
        nlinarith only [h]
    have hh := Nat.mul_le_mul hMv (Nat.le_succ v)
    nlinarith only [he,hh]
  exact ⟨a,u,r,v,ha,rfl,hRaw,hPrep,by omega,hFinal,by omega,by omega,by omega, hVM.trans_le hdLower⟩

#print axioms reserve_repair_caps

end DLP.PaperC
