module

public import Frontier.RudolphAnnulus8J.Proofs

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G Frontier.RudolphAnnulus8H Frontier.RudolphAnnulus8I Frontier.RudolphAnnulus8J
namespace Frontier.RudolphAnnulus8K

/-- Product source, target, and independent smooth extension. -/
abbrev Cylinder := J ×ˢ circle1
abbrev Film := ℝ × ℂ → ℝ × E

def clockIn (r t : ℝ) := r + (1-r)*t
def clockOut (r u : ℝ) := (u-r)/(1-r)
def pushIn (r : ℝ) (p : ℝ × ℂ) := clockIn r p.1 • p.2
def pullOut (r : ℝ) (z : ℂ) := (clockOut r ‖z‖,dir z)
def pointIn (r : ℝ) (p : ℝ × E) := clockIn r p.1 • p.2
def pointOut (r : ℝ) (x : E) :=
  (clockOut r (Real.sqrt (radiusSq x)),(Real.sqrt (radiusSq x))⁻¹ • x)

def openArc (u : ℝ) := 1 + u*I
def coordinates (z : ℂ) (p : ℝ × ℝ) := (p.1,dir (openArc p.2) * z)

def localMap (r : ℝ) (z : ℂ) := pushIn r ∘ coordinates z
def localInv (r : ℝ) (z y : ℂ) := (clockOut r ‖y‖,(y/z).im / (y/z).re)

abbrev Chart_Stmt : Prop :=
  ∀ {r z} {p : ℝ × ℝ}, r ∈ Ioo (0:ℝ) 1 → z ∈ circle1 → p.1 ∈ J →
    localInv r z (localMap r z p) = p ∧
    Function.Bijective (fderiv ℝ (localMap r z) p)

abbrev Shell_Stmt : Prop :=
  ∀ {r}, r ∈ Ioo (0:ℝ) 1 →
    (∀ x ∈ Cylinder, pullOut r (pushIn r x) = x) ∧
    (∀ x ∈ annulus r, pushIn r (pullOut r x) = x) ∧
    (∀ t ∈ J, ∀ x ∈ sphere3, pointOut r (pointIn r (t,x)) = (t,x)) ∧
    (∀ x, 0 < radiusSq x → pointIn r (pointOut r x) = x)

end Frontier.RudolphAnnulus8K
end
