module

public import Frontier.RudolphSmoothNewton.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth

namespace Frontier.RudolphSmoothEdge

/-- A centered critical line and a nonzero constant germ yield a strictly
smaller vertical order after a single ramified change of variables. -/
abbrev Edge_Stmt : Prop :=
  ∀ (f : E → ℂ) (m : ℕ), AnalyticAt ℂ f 0 → 1 < m →
    analyticOrderAt (fun y => f (0,y)) 0 = m →
    (∀ᶠ t in 𝓝 (0:ℂ), deriv (fun y => f (t,y)) 0 = 0) →
    (¬ ∀ᶠ t in 𝓝 (0:ℂ), f (t,0) = 0) →
    ∃ (d q j : ℕ) (c : ℂ) (g : E → ℂ),
      0 < d ∧ 0 < q ∧ 0 < j ∧ j < m ∧ AnalyticAt ℂ g 0 ∧
      analyticOrderAt (fun y => g (0,y)) 0 = j ∧
      ∀ᶠ z in 𝓝 (0:E), f (z.1^d,z.1^q * (c+z.2)) = z.1^(q*m) * g z

end Frontier.RudolphSmoothEdge
end
