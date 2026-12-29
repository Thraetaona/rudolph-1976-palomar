module

public import Frontier.RudolphAnnulus8F.Proofs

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F
namespace Frontier.RudolphAnnulus8G

/-- Local ambient chart for transporting the inserted strand. -/
def tunnel (a : Loop) (w : ℂ) (x : E) :=
  a x.1 + normal2 (X a x.1) (Y a x.1) w x.2

def arc (r : ℝ) := (fun t => standard (ray t)) '' Icc r 1

abbrev Framed_Stmt : Prop :=
  ∀ {k l r a}, Direct k l r a → ∃ w : ℂ, w ≠ 0 ∧
    ∀ x ∈ arc r, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (tunnel a w) y) ∧
       Function.Injective (fderiv ℝ (tunnel a w) x)

abbrev Idle_Stmt : Prop :=
  ∀ {a w z}, w ≠ 0 → a =ᶠ[𝓝 z] standard →
    tunnel a w =ᶠ[𝓝 (standard z)] id

abbrev Zero_Stmt : Prop :=
  ∀ (a : Loop) w z, tunnel a w (standard z) = a z

end Frontier.RudolphAnnulus8G
end
