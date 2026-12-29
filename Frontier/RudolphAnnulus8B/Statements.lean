module

public import Frontier.RudolphAnnulus8A.Proofs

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
open Frontier.RudolphAnnulus8A
namespace Frontier.RudolphAnnulus8B

def swapD (r : ℝ) (z : ℂ) := (r/normSq z) • z

def swapE (r : ℝ) (x : E) := (r/radiusSq x) • x

def turn (r : ℝ) (a : Loop) (z : ℂ) := swapE r (a (swapD r z))

abbrev Turn_Stmt : Prop :=
  ∀ {k l r a}, Knot k → Knot l → Direct k l r a → Direct l k r (turn r a)

abbrev Straight_Stmt : Prop :=
  ∀ {k r s a}, Knot k → 0 < r → 0 < s → Straight a k s →
    Straight (turn r a) k (r/s)

abbrev Symm_Stmt : Prop :=
  ∀ {k l}, Knot k → Knot l → Concord k l → Concord l k

end Frontier.RudolphAnnulus8B
end
