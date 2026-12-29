module

public import Frontier.RudolphClassical7Piece.Proofs
public import Frontier.RudolphClassical7Conclusion.Proofs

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
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome Frontier.RudolphClassical7Vertical Frontier.RudolphClassical7Fold Frontier.RudolphClassical7Piece
open Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
namespace Frontier.RudolphClassical7Surgery


def joint (d e : Loop) (z : ℂ) := if 0 ≤ z.im then piece 1 d z else piece (-1) e z

abbrev Surgery_Stmt : Prop :=
  ∀ {a b c d e}, Splice a b c → Ready a d → Ready c e → Disk b (joint d e)

abbrev Deletion_Stmt : Prop := Delete

abbrev Laws_Stmt : Prop := Classes value

abbrev Equality_Stmt : Prop :=
  ∀ {a b c}, Splice a (Frontier.RudolphSmooth.inverse b) c →
    (value a = value b ↔ ∃ d, Disk c d)

abbrev Bridge_Stmt : Prop := Rudolph ↔ LinearIndependent ℤ (value ∘ knot)

end Frontier.RudolphClassical7Surgery
end

