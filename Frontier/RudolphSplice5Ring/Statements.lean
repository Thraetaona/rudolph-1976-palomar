module

public import Frontier.RudolphSplice5Unary.Proofs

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
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift Frontier.RudolphSplice5Unary
  Frontier.RudolphBook4Angle Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Bridge Frontier.RudolphCapPage Frontier.RudolphDiskExterior
  Frontier.RudolphMeridianLog Frontier.RudolphCircle
open scoped ContDiff unitInterval
namespace Frontier.RudolphSplice5Ring

/-- Independent chart over a knot. The closed band is required only
above the circle. No disk values or extension over the disk are used. -/
structure Ring (k : Loop) (e : Local) (r : ℝ) : Prop where
  frame : Frame k e
  pos : 0 < r
  band : ∀ z ∈ circle1, ∀ y : ℂ, ‖y‖ ≤ r → (z,y) ∈ e.source
  sphere : ∀ p ∈ e.source, e p ∈ sphere3 ↔ p.1 ∈ circle1

abbrev Ring_Stmt : Prop :=
  ∀ {k e}, Frame k e → ∀ᶠ r in 𝓝[>] (0:ℝ), Ring k e r

abbrev Extend_Stmt : Prop :=
  ∀ {k e r}, Ring k e r → ∀ {a}, 0 < a → a < r →
    ∀ (D : C(I × Torus,Torus)), Causes D → ∃ h : ↥(outer e a) ≃ₜ ↥(outer e a),
      RudolphBook4Collar.Acts e a h (fun p => D (1,p)) ∧ ∀ x, x.val ∈ outer e r → h x = x

abbrev Tube_Stmt : Prop :=
  ∀ {k e r}, Ring k e r → ∀ {a}, 0 < a → a ≤ r →
    let T : Chart := fun x => e (x.1,x.2)
    Tube T a ∧ RudolphBookSatellite.outside T a = outer e a

end Frontier.RudolphSplice5Ring
end
