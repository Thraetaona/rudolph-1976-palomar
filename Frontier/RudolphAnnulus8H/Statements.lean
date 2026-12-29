module

public import Frontier.RudolphAnnulus8G.Proofs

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G
namespace Frontier.RudolphAnnulus8H

/-- Local conditions sufficient for a single insertion into an annulus.
The output stays strictly between the faces in the interior. -/
def Pass (F : E → E) (r : ℝ) (x : E) : Prop :=
  F x = x ∨ (r^2 < radiusSq (F x) ∧ radiusSq (F x) < 1)

def Room (a : Loop) (r : ℝ) (F : E → E) (U : Set E) : Prop :=
  (∀ z, F (standard z) = a z) ∧ InjOn F U ∧
    ∀ x ∈ U, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y) ∧
      Function.Injective (fderiv ℝ F x) ∧ Pass F r x ∧
      (∀ z ∈ annulus r, F x = a z → x = standard z) ∧
      (radiusSq x = r^2 ∨ radiusSq x = 1 → F x = x)

abbrev Room_Stmt : Prop :=
  ∀ {k l r a}, Upper k → Upper l → Both k l r a →
    ∃ F U, IsOpen U ∧ arc r ⊆ U ∧ Room a r F U

abbrev Uniform_Stmt : Prop :=
  ∀ {r : ℝ} {U}, IsOpen U → arc r ⊆ U →
    ∃ V ∈ 𝓝 (standard (-I)), ∀ x ∈ V, ∀ t ∈ Icc r 1, t • x ∈ U

end Frontier.RudolphAnnulus8H
end
