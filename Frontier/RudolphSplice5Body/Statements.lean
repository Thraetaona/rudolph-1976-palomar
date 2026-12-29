module

public import Frontier.RudolphSplice5Refit.Proofs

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
open Frontier.RudolphSplice5Refit Frontier.RudolphSplice5Shift Frontier.RudolphBook4Frame
  Frontier.RudolphAmbientPatch Frontier.RudolphAmbientSum
open scoped ContDiff
namespace Frontier.RudolphSplice5Body

def along (x y : E) := y.1 * conj x.1 + y.2 * conj x.2
def across (x y : E) := x.1*y.2 - x.2*y.1
def emit (x : E) (a b : ℂ) : E := (x.1*a - conj x.2*b,x.2*a + conj x.1*b)

def u (k : Loop) (z : ℂ) := (along (k z) (tangent k z)).im
def v (k : Loop) (z : ℂ) := across (k z) (tangent k z)
def drift (k : Loop) (w z : ℂ) := v k z - w*(u k z : ℂ)
def Good (k : Loop) (w : ℂ) := w ≠ 0 ∧ ∀ z ∈ circle1, drift k w z ≠ 0

def argX (w z d : ℂ) := z*d/w
def alpha (k : Loop) (w z d : ℂ) := (1-u k z)*(argX w z d).re
def beta (k : Loop) (w z d : ℂ) :=
  w*(alpha k w z d : ℂ) - drift k w z * argX w z d

def normal (k : Loop) (w z d : ℂ) :=
  emit (k z) ((alpha k w z d : ℂ)*Complex.I) (beta k w z d)

abbrev Emit_Stmt : Prop :=
  ∀ x ∈ sphere3, (∀ y, emit x (along x y) (across x y) = y) ∧
    ∀ a b, along x (emit x a b) = a ∧ across x (emit x a b) = b ∧
      radiusSq (emit x a b) = normSq a + normSq b

abbrev Span_Stmt : Prop :=
  ∀ {k w}, Knot k → Good k w → ∀ z ∈ circle1, ∀ (a b : ℝ) (d : ℂ),
    a • k z + b • tangent k z + normal k w z d = 0 → a = 0 ∧ b = 0 ∧ d = 0

end Frontier.RudolphSplice5Body
end
