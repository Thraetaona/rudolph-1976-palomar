module

public import Frontier.RudolphClassical7Widen.Proofs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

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
namespace Frontier.RudolphAnnulus8A

/-- Parametrize both ends with increasing angle. No prescribed derivatives. -/
def Direct (k l : Loop) (r : ℝ) (a : Loop) : Prop :=
  Band k l r a ∧ EqOn a k circle1 ∧ ∀ z ∈ circle1, a (r • z) = r • l z

def Concord (k l : Loop) : Prop := ∃ r a, Direct k l r a

def cone (k : Loop) (z : ℂ) := ‖z‖ • k (dir z)

def Straight (a k : Loop) (r : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = r → a =ᶠ[𝓝 z] cone k

def sweep (H : ℝ × ℂ → E) (z : ℂ) :=
  ‖z‖ • H (Real.smoothTransition (2 - 2*‖z‖),dir z)

abbrev Track_Stmt : Prop :=
  ∀ {k l}, Knot k → Isotopic k l → Concord k l

abbrev Cone_Stmt : Prop :=
  ∀ {k}, Knot k → ∀ {r}, r ∈ Ioo (0:ℝ) 1 → Direct k k r (cone k)

abbrev Radius_Stmt : Prop :=
  ∀ {k}, Knot k → Collar k (cone k)

end Frontier.RudolphAnnulus8A
end
