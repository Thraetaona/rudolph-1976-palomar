module

public import Frontier.RudolphAnnulus8H.Proofs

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G Frontier.RudolphAnnulus8H
namespace Frontier.RudolphAnnulus8I

/-- The same knotted cylinder is inserted along the entire parameter arc. -/
def insert (F : E → E) (b : Loop) := F ∘ cone b

abbrev Insert_Stmt : Prop :=
  ∀ {k l r a}, Direct k l r a → ∀ {F U V}, Room a r F U →
    (∀ x ∈ V, ∀ t ∈ Icc r 1, t • x ∈ U) →
    ∀ {b}, Knot b → Near b V →
      Direct (sumLoop k b) (sumLoop l b) r (insert F b)

abbrev Add_Stmt : Prop :=
  ∀ {k l b}, Upper k → Upper l → Concord k l → Knot b →
    ∃ u v, Plus k b u ∧ Plus l b v ∧ Concord u v

end Frontier.RudolphAnnulus8I
end
