import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace DLP.PaperC

/-- Normalizing the sparse two-column switch count keeps the hole,
collision, and unchanged-entry terms additive. -/
theorem reserve_sparse_switch_expansion {p m N W hX hY q : ℝ}
    (hp : 0 < p) (hm : 0 < m) (hN : 0 < N) :
    let dx := p/m + W
    let dy := p/N + W
    (dy * (hX + q*dx + dx) + dx * (hY + q*dy + dy) + dx + dy) / p =
      hX/N + hY/m + W*(hX+hY)/p +
        (2*q+2)*(p/(m*N) + W/m + W/N + W^2/p) +
        1/m + 1/N + 2*W/p := by
  dsimp
  field_simp
  ring

#print axioms reserve_sparse_switch_expansion

end DLP.PaperC
