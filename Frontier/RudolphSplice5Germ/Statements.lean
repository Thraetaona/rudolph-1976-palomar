module

public import Frontier.RudolphSplice5Window.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff
namespace Frontier.RudolphSplice5Germ

def base (x : E) : E := (Real.sqrt (1-normSq x.2) • x.1,x.2)

/-- Smooth coordinates only as a germ about the knot. Centered on the
given parametrization and standard at both poles as ambient germs. -/
def Centered (k : Loop) (T : Chart) :=
  ∃ h : E → E, (∀ p ∈ Core, h p = k p.1 ∧ Function.Injective (fderiv ℝ h p) ∧
      (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ h x ∧ (h x ∈ sphere3 ↔ x.1 ∈ circle1)) ∧
      (p.1.im = 0 → h =ᶠ[𝓝 p] base)) ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z : Circle, ∀ y : ℂ, ‖y‖ ≤ r → T (z,y) = h (z,y)

abbrev Independent_Stmt : Prop :=
  ∀ {k T}, Knot k → Centered k T → Independent k T

abbrev Joint_Stmt : Prop :=
  ∀ {a b c T U}, Splice a b c → Centered a T → Centered b U → Centered c (joint T U)

end Frontier.RudolphSplice5Germ
end
