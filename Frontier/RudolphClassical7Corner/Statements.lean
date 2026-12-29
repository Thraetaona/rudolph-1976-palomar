module

public import Frontier.RudolphClassical7Binary.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink Frontier.RudolphClassical7Binary
namespace Frontier.RudolphClassical7Corner

def Region (f : ℂ → ℝ) (a : Loop) :=
  Knot a ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ circle1,
    a z ≠ standard z → ε < f z ∧ ε < f (a z).1

def sqzone (s t : ℝ) (z : ℂ) := min (s*z.im) (t*z.re)

abbrev Corner_Stmt : Prop :=
  ∀ {a}, Knot a → ∀ s t : ℝ, s^2 = 1 → t^2 = 1 →
    ∃ b, Isotopic a b ∧ Region (sqzone s t) b

abbrev Sides_Stmt : Prop :=
  ∀ {a s t}, Region (sqzone s t) a →
    (s = 1 → Upper a) ∧ (s = -1 → Lower a) ∧
    (t = 1 → Lower (rot I a)) ∧ (t = -1 → Upper (rot I a))

end Frontier.RudolphClassical7Corner
end

