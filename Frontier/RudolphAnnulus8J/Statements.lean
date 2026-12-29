module

public import Frontier.RudolphAnnulus8I.Proofs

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G Frontier.RudolphAnnulus8H Frontier.RudolphAnnulus8I
namespace Frontier.RudolphAnnulus8J

/-- Arbitrary proper smooth annulus in concentric shells, preserving the
two oriented boundary images. No restrictions on interior critical points. -/
def Annular (k l : Loop) :=
  ∃ r a, Band k l r a ∧ Oriented a k ∧ Oriented (zoom r⁻¹ a) l

abbrev Common_Stmt : Prop :=
  ∀ {k l b x y}, Plus k b x → Plus l b y → Concord k l → Concord x y

abbrev Concord_Stmt : Prop :=
  ∀ {k l}, Knot k → Knot l → (Concord k l ↔ value k = value l)

abbrev Equality_Stmt : Prop :=
  ∀ {k l}, Knot k → Knot l → (Annular k l ↔ value k = value l)

abbrev Difference_Stmt : Prop :=
  ∀ {k l c}, Knot l → Plus k (Frontier.RudolphSmooth.inverse l) c →
    (Annular k l ↔ ∃ d, Disk c d)

end Frontier.RudolphAnnulus8J
end
