module

public import Frontier.RudolphClassical6Branch.Proofs
public import Frontier.RudolphClassical6Values.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
open Set Complex Filter Topology Polynomial
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothUnitary Frontier.RudolphSmoothArc

namespace Frontier.RudolphClassical6Links
open Frontier.RudolphClassical6Projection Frontier.RudolphClassical6Branch
  Frontier.RudolphAmbientOriented Frontier.RudolphOrientedLink

/-- An isolated singular plane zero set with prime local vanishing ideal.
There is no parametrization, knot type or small-sphere hypothesis. -/
abbrev Curve := {f : E → ℂ // Singular f ∧ PrimeZero f}

def Small (f : E → ℂ) (k : Loop) : Prop :=
  Knot k ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    (∃ l, BoundaryLink f r l) ∧
    (∀ l, PositiveLink f r l ↔ BoundaryLink f r l) ∧
    ∀ l, BoundaryLink f r l → Ambient l k

def Links (L : Curve → Loop) := ∀ f, Small f.val (L f)

abbrev Existence_Stmt : Prop := ∃ L, Links L

abbrev Unique_Stmt : Prop :=
  ∀ {f g : E → ℂ} {k l}, Small f k → Small g l →
    (∀ᶠ x in 𝓝 (0:E), f x = 0 ↔ g x = 0) → Ambient k l

abbrev Recognition_Stmt : Prop :=
  ∀ {L}, Links L → ∀ k, Algebraic k ↔
    Knot k ∧ ∃ f : Curve, Ambient (L f) k

end Frontier.RudolphClassical6Links
end
