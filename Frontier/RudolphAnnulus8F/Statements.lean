module

public import Frontier.RudolphAnnulus8E.Proofs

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E
namespace Frontier.RudolphAnnulus8F

def X (a : Loop) (z : ℂ) : E := fderiv ℝ a z 1
def Y (a : Loop) (z : ℂ) : E := fderiv ℝ a z I

def vertical (x y : E) : ℝ := (along x y).im

def miss (x y : E) (w : ℂ) := across x y - w * vertical x y

def tilt (x y : E) (w d : ℂ) := (1 - vertical x y)*(d/w).re

def second (x y : E) (w d : ℂ) := w*(tilt x y w d : ℂ) - miss x y w*(d/w)

def normal2 (x y : E) (w d : ℂ) : E :=
  (radiusSq x)⁻¹ • emit x (tilt x y w d * I) (second x y w d)

def ray (t : ℝ) := t • (-I)

abbrev Choice_Stmt : Prop :=
  ∀ {k l a r}, Direct k l r a → ∃ w : ℂ, w ≠ 0 ∧
    ∀ t ∈ Icc r 1, miss (X a (ray t)) (Y a (ray t)) w ≠ 0

abbrev Span_Stmt : Prop :=
  ∀ {x y : E} {w : ℂ}, 0 < radiusSq x → w ≠ 0 → miss x y w ≠ 0 →
    ∀ (u v : ℝ) (d : ℂ), u • x + v • y + normal2 x y w d = 0 → u = 0 ∧ v = 0 ∧ d = 0

abbrev Idle_Stmt : Prop :=
  ∀ {w : ℂ}, w ≠ 0 → ∀ d, normal2 (standard 1) (standard I) w d = (0,d)

end Frontier.RudolphAnnulus8F
end
