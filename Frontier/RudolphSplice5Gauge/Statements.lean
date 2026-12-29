module

public import Frontier.RudolphSplice5Dock.Proofs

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock
namespace Frontier.RudolphSplice5Gauge

/-- Disk gauge based at the internal point s*t*i. Its parameter D is
the squared disk radius less the squared center distance. -/
def gauge (s t D : ℝ) (x : ℂ) :=
  (s*t*x.im + Real.sqrt ((s*t*x.im)^2 + D*normSq x))/D

def sliced (s t η D : ℝ) (x : ℂ) :=
  max (gauge s t D x) (-s*x.im/(t-η))

def project (g h : ℂ → ℝ) (x : ℂ) := (g x/h x) • x

structure Scale (g : ℂ → ℝ) : Prop where
  cont : Continuous g
  zero : g 0 = 0
  pos : ∀ x, x ≠ 0 → 0 < g x
  hom : ∀ a, 0 < a → ∀ x, g (a • x) = a*g x

abbrev Gauges_Stmt : Prop :=
  ∀ {s t η D : ℝ}, 0 < D → η < t →
    Scale (gauge s t D) ∧ Scale (sliced s t η D) ∧
      ∀ x, (gauge s t D x ≤ 1 ↔ normSq x + 2*(s*t*x.im) ≤ D) ∧
        (gauge s t D x = 1 ↔ normSq x + 2*(s*t*x.im) = D)

abbrev Project_Stmt : Prop :=
  ∀ {g h}, Scale g → Scale h → g ≤ h → Continuous (project g h) ∧
    Function.Bijective (project g h) ∧ ∀ x, h (project g h x) = g x ∧
      (h x = g x → project g h x = x)

end Frontier.RudolphSplice5Gauge
end
