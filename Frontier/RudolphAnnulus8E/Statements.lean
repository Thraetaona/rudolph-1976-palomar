module

public import Frontier.RudolphAnnulus8D.Proofs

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D
namespace Frontier.RudolphAnnulus8E

def chain (r : ℝ) (a b : Loop) := attach r b a

abbrev Chain_Stmt : Prop :=
  ∀ {k l m r s a b}, Knot k → Knot l → Knot m → Both k l r a → Both l m s b →
    Direct k m (r*s) (chain r a b)

abbrev Trans_Stmt : Prop :=
  ∀ {k l m}, Knot k → Knot l → Knot m → Concord k l → Concord l m → Concord k m

abbrev Ambient_Stmt : Prop :=
  ∀ {k l u v}, Knot k → Knot l → Knot u → Knot v →
    Isotopic k u → Isotopic l v → (Concord k l ↔ Concord u v)

end Frontier.RudolphAnnulus8E
end
