module

public import Frontier.RudolphAnnulus8L.Proofs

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G Frontier.RudolphAnnulus8H Frontier.RudolphAnnulus8I Frontier.RudolphAnnulus8J Frontier.RudolphAnnulus8K Frontier.RudolphAnnulus8L
namespace Frontier.RudolphAnnulus8M

/-- Smooth concordance by an oriented embedded parameterized annulus
in the literal product. Both boundary parametrizations may vary. -/
def ProductConcordant (k l : Loop) := ∃ A, Movie k l A

abbrev Roll_Stmt : Prop :=
  ∀ {k l A}, Movie k l A → ∀ {r}, r ∈ Ioo (0:ℝ) 1 → Band k l r (rolled r A) ∧
    Oriented (rolled r A) k ∧ Oriented (zoom r⁻¹ (rolled r A)) l

abbrev Unroll_Stmt : Prop :=
  ∀ {k l r a}, Knot k → Knot l → Direct k l r a → Movie k l (unrolled r a)

abbrev Product_Stmt : Prop :=
  ∀ {k l}, Knot k → Knot l → (ProductConcordant k l ↔ value k = value l)

abbrev Ray_Stmt : Prop :=
  ∀ {k l c}, Knot l → Plus k (Frontier.RudolphSmooth.inverse l) c →
    (ProductConcordant k l ↔ ∃ d, Disk c d)

abbrev Compare_Stmt : Prop :=
  (∀ {k l}, Knot k → Knot l → (ProductConcordant k l ↔ value k = value l)) ∧
  (Rudolph ↔ LinearIndependent ℤ (value ∘ knot))

end Frontier.RudolphAnnulus8M
end
