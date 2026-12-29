module

public import Frontier.RudolphSmooth.Statements
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Complex
open scoped ContDiff ComplexConjugate
noncomputable section

namespace Frontier.RudolphSmoothTorus
open Frontier.RudolphSmooth

/-- Positive (p,q) curve on a standard torus in the round unit sphere.
The ratio of the two radii is c. -/
def scale (c : ℝ) := (Real.sqrt (1 + c^2))⁻¹

def torus (p q : ℕ) (c : ℝ) (z : ℂ) : E :=
  (scale c • z^p, (c * scale c) • z^q)

def curve (p q : ℕ) (x : E) := x.1^q - x.2^p

abbrev Link_Stmt : Prop :=
  ∀ p q : ℕ, 1 < p → 1 < q → p.Coprime q →
    ∀ r : ℝ, 0 < r → ∃ c : ℝ, 0 < c ∧ PositiveLink (curve p q) r (torus p q c)

abbrev Algebraic_Stmt : Prop :=
  ∀ p q : ℕ, 1 < p → 1 < q → p.Coprime q →
    ∀ c : ℝ, 0 < c → Algebraic (torus p q c)

abbrev TorusTrack_Stmt : Prop :=
  ∀ p q : ℕ, 1 < p → 1 < q → p.Coprime q →
    ∀ c d : ℝ, 0 < c → 0 < d → Track (torus p q c) (torus p q d)

end Frontier.RudolphSmoothTorus
end
