module

public import Frontier.RudolphAnnulus8B.Proofs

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B
namespace Frontier.RudolphAnnulus8C

def Keep (r : ℝ) (f : E → E) := ∀ x, radiusSq x < (r^2+1)/2 → f x = x

abbrev Carry_Stmt : Prop :=
  ∀ {k l r a f g}, Knot k → Knot l → Direct k l r a → Pair f g → Keep r f →
    Direct k l r (f ∘ a) ∧ (Straight a l r → Straight (f ∘ a) l r)

abbrev Neat_Stmt : Prop :=
  ∀ {k l r a}, Knot k → Knot l → Direct k l r a →
    ∃ b, Direct k l r b ∧ Collar k b ∧ (Straight a l r → Straight b l r)

end Frontier.RudolphAnnulus8C
end
