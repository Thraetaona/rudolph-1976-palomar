module

public import Frontier.RudolphAnnulus8C.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
  Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust
  Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
  Frontier.RudolphClassical7Wide Frontier.RudolphClassical7Widen
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C
namespace Frontier.RudolphAnnulus8D

def Both (k l : Loop) (r : ℝ) (a : Loop) :=
  Direct k l r a ∧ Straight a k 1 ∧ Straight a l r

def mask (r : ℝ) (x : E) := Real.smoothTransition ((4*radiusSq x - 2*r^2 - 2)/(1-r^2))

abbrev Outer_Stmt : Prop :=
  ∀ {k l r a}, Knot k → Knot l → Direct k l r a →
    ∃ b, Direct k l r b ∧ Straight b k 1 ∧ (Straight a l r → Straight b l r)

abbrev Both_Stmt : Prop :=
  ∀ {k l r a}, Knot k → Knot l → Direct k l r a → ∃ b, Both k l r b

end Frontier.RudolphAnnulus8D
end
