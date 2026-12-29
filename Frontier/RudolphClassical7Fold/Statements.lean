module

public import Frontier.RudolphClassical7Vertical.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome Frontier.RudolphClassical7Vertical
namespace Frontier.RudolphClassical7Fold

def roofE (x : E) := Real.sqrt (delta x)
def fold (s : ℝ) (x : E) : E := (⟨x.1.re,s*(roofE x-x.1.im)/2⟩,x.2)
def backE (s : ℝ) (x : E) : E := (⟨x.1.re,roofE x-2*s*x.1.im⟩,x.2)
def takeIn (s : ℝ) (z : ℂ) : ℂ := ⟨z.re,roof z.re - 2*s*z.im⟩
def halfDisk (s : ℝ) : Set ℂ := {z | z ∈ disk2 ∧ 0 ≤ s*z.im}

abbrev Id_Stmt : Prop := ∀ {s : ℝ}, s^2 = 1 →
  (Function.LeftInverse (backE s) (fold s) ∧
    ∀ z, fold s (standard (takeIn s z)) = standard z)

abbrev Half_Stmt : Prop := ∀ {s : ℝ}, s^2 = 1 → ∀ z ∈ halfDisk s,
  takeIn s z ∈ disk2 ∧
  (takeIn s z ∈ circle1 ↔ z.im = 0 ∨ z ∈ circle1) ∧
  (z ∈ circle1 → (takeIn s z).im = -roof z.re)

abbrev Fold_Stmt : Prop := ∀ {s : ℝ}, s^2 = 1 → ∀ x ∈ ball4,
  fold s x ∈ ball4 ∧ 0 ≤ s*(fold s x).1.im ∧
  ((fold s x).1.im = 0 ↔ x ∈ sphere3 ∧ 0 ≤ x.1.im) ∧
  (fold s x ∈ sphere3 ↔ x ∈ sphere3 ∧ x.1.im ≤ 0)

end Frontier.RudolphClassical7Fold
end

