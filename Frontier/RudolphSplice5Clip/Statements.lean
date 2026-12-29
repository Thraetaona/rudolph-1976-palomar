module

public import Frontier.RudolphSplice5Gauge.Proofs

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Gauge
namespace Frontier.RudolphSplice5Clip

/-- A global change of first coordinate. On the radius-squared A disk
its image is the clipped disk, with the old boundary sent to the new
boundary including the chord face, and the region above t fixed. -/
structure Clips (s t η A : ℝ) (f : ℂ → ℂ) : Prop where
  cont : Continuous f
  bij : Function.Bijective f
  fixed : ∀ u, t ≤ s*u.im → f u = u
  inside : ∀ u, normSq u ≤ A ↔ normSq (f u) ≤ A ∧ η ≤ s*(f u).im
  edge : ∀ u, normSq u = A ↔
    (normSq (f u) ≤ A ∧ η ≤ s*(f u).im) ∧ (normSq (f u) = A ∨ η = s*(f u).im)

abbrev Clip_Stmt : Prop :=
  ∀ {s t η A : ℝ}, s^2 = 1 → t^2 < A → η < t → ∃ f, Clips s t η A f

abbrev Chord_Stmt : Prop :=
  ∀ {s t η A : ℝ} {f}, Clips s t η A f →
    ∀ v, normSq v ≤ A → η = s*v.im → ∃ u, normSq u = A ∧ f u = v

end Frontier.RudolphSplice5Clip
end
