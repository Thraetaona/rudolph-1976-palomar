module

public import Frontier.RudolphBook4Frame.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear
open Filter
namespace Frontier.RudolphBook4Axes

def tip (p : Torus) (t : ℝ) : E := (p.1,t • (p.2:ℂ))
def height (f : Local) (p : Torus) (t : ℝ) := ‖(f (tip p t)).2‖

/-- Projecting along the other chart's normal axes is a degree-one or
degree-minus-one homeomorphism in the base, uniformly for small normals. -/
abbrev Projection_Stmt : Prop :=
  ∀ {f}, Change f → ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ q : C(Torus,Circle),
    Fiberwise q ∧ Untwisted q ∧ ∀ z w, (q (w,z):ℂ) = (f (tip (z,w) a)).1

/-- Radial rays near the core meet each sufficiently small distance level
at most once. The statement is uniform over both circle parameters. -/
abbrev Rays_Stmt : Prop :=
  ∀ {f}, Change f → ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ p t, t ∈ Icc 0 c →
    tip p t ∈ f.source ∧ StrictMonoOn (height f p) (Icc 0 c)

end Frontier.RudolphBook4Axes
end
