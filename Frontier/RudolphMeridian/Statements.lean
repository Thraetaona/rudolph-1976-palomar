module

public import Frontier.RudolphTube.Statements
public import Frontier.RudolphCircle.Statements
public import Frontier.RudolphSmoothBoundary.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphMeridian
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphCircle
  Frontier.RudolphSingular Frontier.RudolphSmoothBoundary
open scoped unitInterval ComplexConjugate
noncomputable section

def angle (s : Bool) (u : I) : ℂ := if s then (turn u : ℂ) else conj (turn u : ℂ)

/-- At any positive interior normal radius a, take the actual normal circle
over z = 1. Both choices of sign generate integral homology freely. -/
abbrev Meridian_Stmt : Prop :=
  ∀ (d : Loop) (e : OpenPartialHomeomorph E E) (r : ℝ), Tube d e r →
    ∀ a : ℝ, 0 < a → a < r →
    ∃ x ∈ rim d, x.val = e (1,(a : ℂ)) ∧
      ∀ s : Bool, ∃ t : Path x x, (∀ u, (t u).val = e (1,(a : ℂ) * angle s u)) ∧
        (∀ u, t u ∈ rim d) ∧ Integral t

end
end Frontier.RudolphMeridian
