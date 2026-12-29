module

public import Frontier.RudolphImageScope.Proofs
public import Frontier.RudolphZZNeat.Proofs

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

namespace Frontier.RudolphOrientedLink
open Frontier.RudolphAmbientOriented Frontier.RudolphImageScope Frontier.RudolphZZNeat

/-- At a regular complex point, v spans the tangent complex line and is
tangent to the sphere. Outward vectors exist. Every outward vector n = c • v
has (n,v) positively oriented in the complex frame (v, I • v). -/
def Boundary (f : E → ℂ) (x v : E) : Prop :=
  v ≠ 0 ∧ fderiv ℂ f x v = 0 ∧ fderiv ℝ radiusSq x v = 0 ∧
  (∀ n, fderiv ℂ f x n = 0 ↔ ∃ c : ℂ, c • v = n) ∧
  (∃ n, fderiv ℂ f x n = 0 ∧ 0 < fderiv ℝ radiusSq x n) ∧
  ∀ c : ℂ, 0 < fderiv ℝ radiusSq x (c • v) → 0 < -c.im

def BoundaryLink (f : E → ℂ) (r : ℝ) (k : Loop) : Prop :=
  Knot k ∧ (fun z => r • k z) '' circle1 = {x | radiusSq x = r^2 ∧ f x = 0} ∧
    ∀ z ∈ circle1, Boundary f (r • k z) (r • tangent k z)

def BoundaryAlgebraic (k : Loop) : Prop :=
  Knot k ∧ ∃ (f : E → ℂ) (ε : ℝ), 0 < ε ∧ f 0 = 0 ∧ fderiv ℂ f 0 = 0 ∧
    (∀ x, radiusSq x < ε^2 → AnalyticAt ℂ f x ∧
      (f x = 0 → x ≠ 0 → fderiv ℂ f x ≠ 0)) ∧
    ∀ r ∈ Ioo (0 : ℝ) ε, ∃ l, BoundaryLink f r l ∧ Ambient l k

def BoundaryRudolph : Prop :=
  ∀ {n : ℕ} (K : Fin n → Loop) (a : Fin n → ℤ),
    (∀ i, BoundaryAlgebraic (K i)) → (∀ i, ¬ Ambient (K i) standard) →
    (∀ i j, Ambient (K i) (K j) → i = j) →
    ∀ {m : ℕ} (idx : Fin m → Fin n) (pos : Fin m → Bool),
    (∀ i, count idx pos i = a i) →
    ∀ k d, ImageSum (List.ofFn (occurrence K idx pos)) k → Neat k d → ∀ i, a i = 0

abbrev Link_Stmt : Prop :=
  ∀ (f : E → ℂ) (r : ℝ) (k : Loop), 0 < r →
    (∀ x, radiusSq x = r^2 → f x = 0 → AnalyticAt ℂ f x ∧ fderiv ℂ f x ≠ 0) →
    (PositiveLink f r k ↔ BoundaryLink f r k)

abbrev Compare_Stmt : Prop :=
  (∀ k, Algebraic k ↔ BoundaryAlgebraic k) ∧ (Rudolph ↔ BoundaryRudolph)

end Frontier.RudolphOrientedLink
end
