module

public import Frontier.RudolphLongitude.Proofs

@[expose] public section



set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth
open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Polynomial

open Frontier.RudolphContact Frontier.RudolphDisplacement Frontier.RudolphSheetProduct
open Frontier.RudolphCableDegree Frontier.RudolphSmoothBraids
open Frontier.RudolphLongitude
namespace Frontier.RudolphCableTube

def width (a : ℕ → ℂ) (t : Stage) (r : ℝ) := ‖a t.β‖ * r^t.β

def shift (a : ℕ → ℂ) (t : Stage) (r : ℝ) (z : ℂ) :=
  a t.β * (r : ℂ)^t.β * z^(t.β/t.after)

def tube (m : ℕ) (a : ℕ → ℂ) (t : Stage) (r : ℝ) (z : E) :=
  chart (z.1^(m/t.before)) (center a t (r^t.before • z.1) + z.2)

def solid (δ : ℝ) : Set E := circle1 ×ˢ {w : ℂ | ‖w‖ ≤ δ}

/-- The exact solid tube in the round sphere. The second coordinate
in these tube parameters uses the vertical complex orientation. -/
structure Cabling (m : ℕ) (a : ℕ → ℂ) (t : Stage) (r : ℝ) : Prop where
  radius : 0 < width a t r
  continuous : Continuous (tube m a t r)
  round : MapsTo (tube m a t r) (solid (width a t r)) sphere3
  embedded : InjOn (tube m a t r) (solid (width a t r))
  central : ∀ z, core m a t r z = tube m a t r (z,0)
  slope : ∀ z ∈ circle1, ‖shift a t r z‖ = width a t r ∧
    satellite m a t r z = tube m a t r (z^t.p,shift a t r z)
  innerKnot : Knot (core m a t r)
  outerKnot : Knot (satellite m a t r)
  primitive : t.p.Coprime t.q
  preferred : ∃ F : C(E,ℂ), Framing m a t r F

abbrev Separate_Stmt : Prop :=
  ∀ m a t, 0 < m → Contact m a t →
    ∀ᶠ u in 𝓝[≠] (0 : ℂ), ∀ ζ ∈ roots m, ζ ∉ roots t.before →
      2 * width a t ‖u‖ < ‖cut a t.β (ζ*u) - cut a t.β u‖

abbrev Cabling_Stmt : Prop :=
  ∀ m a ts, 0 < m → (∀ n ≤ m, a n = 0) → Tower m a ts →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ ts, Cabling m a t r

end Frontier.RudolphCableTube
end
