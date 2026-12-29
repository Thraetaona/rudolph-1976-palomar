module

public import Frontier.RudolphAmbientFlat.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientBoost

def height (t : ℝ) (z : ℂ) : ℝ := 1 + t*z.im

def width (t : ℝ) : ℝ := Real.sqrt (1-t^2)

def param (t : ℝ) (z : ℂ) : ℂ :=
  (height t z)⁻¹ • ((width t * z.re : ℝ) • (1:ℂ) + (z.im+t) • I)

def boost (t : ℝ) (x : E) : E :=
  (param t x.1,((height t x.1)⁻¹ * width t) • x.2)

def push (k : Loop) (t : ℝ) : Loop := boost t ∘ k ∘ param (-t)

/-- Hyperbolic translations preserving the round sphere and its standard circle. -/
abbrev Boost_Stmt : Prop :=
  ∀ t : ℝ, |t| < 1 →
    (∀ x ∈ sphere3, boost t x ∈ sphere3 ∧ boost (-t) (boost t x) = x) ∧
    (∀ z ∈ circle1, param t z ∈ circle1 ∧ param (-t) (param t z) = z ∧
      0 < (height t z)⁻¹ * width t ∧
      fderiv ℝ (param t) z (I*z) = ((height t z)⁻¹ * width t) • (I * param t z)) ∧
    ∀ k, Knot k → Knot (push k t) ∧ Track k (push k t)

/-- A standard lower arc with open slack at both poles. -/
def Upper (a : Loop) : Prop :=
  Knot a ∧ (∀ z ∈ circle1, 0 < z.im → 0 < (a z).1.im) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ circle1, z.im < ε → a z = standard z

abbrev Upper_Stmt : Prop := ∀ k, Knot k → ∃ a, Upper a ∧ Isotopic k a

end Frontier.RudolphAmbientBoost
end
