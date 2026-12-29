module

public import Frontier.RudolphSurface6HChart.Proofs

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
namespace Frontier.RudolphSurface6IArc

open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge
open Set Complex Frontier.RudolphSurface6HChart
variable {p q : ℕ}

def slot (p q : ℕ) (v : ℝ) (j : ℕ) (t : ℝ) : Circle :=
  cis ((v + j + 1/2 + t)/((p:ℝ)*q))

def segment (p q : ℕ) (v : ℝ) (j : ℕ) (t : ℝ) : Point :=
  (cis ((v + j + 1/2 + t)/q),
    (cis ((v + j + 1)/p) : ℂ) * (1 - (cis t:ℂ))^((p:ℂ)⁻¹))

abbrev Uniqueness_Stmt : Prop :=
  ∀ {p : ℕ}, 0 < p → ∀ f g : ℝ → ℂ, Continuous f → Continuous g →
    (∀ t, f t ^ p = g t ^ p) → (∀ t ∈ Ioo (0:ℝ) 1, g t ≠ 0) →
    f (1/2) = g (1/2) → ∀ t ∈ Ioo (0:ℝ) 1, f t = g t

/-- One entire step between adjacent branch contacts. The sheet depends
on j+1, while the base angle starts at j plus a half. -/
abbrev Arc_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (v : ℝ) (j : ℕ) (t : I),
    ray p q (slot p q v j t) (cis v) = segment p q v j t

abbrev Endpoints_Stmt : Prop :=
  ∀ {p : ℕ}, 0 < p → ∀ (q : ℕ) (v : ℝ) (j : ℕ),
    (segment p q v j 0).2 = 0 ∧ segment p q v j 1 = segment p q v (j+1) 0

end Frontier.RudolphSurface6IArc
end

