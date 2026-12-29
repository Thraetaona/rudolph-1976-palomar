module

public import Frontier.RudolphSurface6GFrame.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6HChart

open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge
open Set Complex
variable {p q : ℕ}

/-- Extend normal coordinates to branch contact with the continuous
principal power. The logarithm formula itself has the wrong value at zero. -/
def ray (p q : ℕ) (z : Circle) (w : ℂ) : Point :=
  (z ^ p,(z:ℂ)^q * (1 + w / (z:ℂ)^(p*q))^((p:ℂ)⁻¹))

def growth (r : Radial) (t : I) := (1 - (t:ℝ)) * r.val + (t:ℝ)

def reach (p q : ℕ) (s : Bool) (v : Circle) (r : Radial) (a : Circle × I) : Point :=
  ray p q (longitude s a.1) ((growth r a.2:ℂ) * v)

abbrev Chart_Stmt : Prop :=
  ∀ {p : ℕ}, 0 < p → ∀ (q : ℕ) (s : Bool) (v : Circle) (r : Radial),
    Continuous (reach p q s v r) ∧
    (∀ z, reach p q s v r (z,0) = location p q s v z r ∧
      reach p q s v r (z,1) = ray p q (longitude s z) v) ∧
    ∀ a, reach p q s v r a ∈ shell p q ∧
      direction (value p q (reach p q s v r a)) = v

abbrev Power_Stmt : Prop :=
  ∀ {p : ℕ}, 0 < p → ∀ (q : ℕ) (z : Circle) (w : ℂ), ‖w‖ ≤ 1 →
    (ray p q z w).2 ^ p = (z:ℂ)^(p*q) + w ∧
    value p q (ray p q z w) = w ∧ ‖(ray p q z w).2‖ ≤ 2

end Frontier.RudolphSurface6HChart
end

