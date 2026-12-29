module

public import Frontier.RudolphCapPage.Proofs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

namespace Frontier.RudolphPatternChart

abbrev Point := Circle × ℂ
def solid (r : ℝ) : Set Point := {x | ‖x.2‖ ≤ r}
def cutoff (w : ℂ) : ℝ := max 0 (min 1 (3 - ‖w‖))
def value (p q : ℕ) (x : Point) : ℂ := x.2 ^ p - cutoff x.2 * (x.1:ℂ) ^ q
def disk (p q : ℕ) : Set Point := {x | ‖value p q x‖ ≤ 1/2}
def strand (p q : ℕ) (z : Circle) : Point := (z^p,(z:ℂ)^q)

/-- A global product chart on the closed small tube. The displacement is
exactly the defining function, so constant phase marks the longitude. -/
def normal (p q : ℕ) (x : Point) : Point :=
  (x.1^p,(x.1:ℂ)^q * exp (log (1 + x.2 / (x.1:ℂ)^(p*q)) / p))

abbrev Chart_Stmt : Prop :=
  ∀ p q : ℕ, 0 < p → p.Coprime q →
    (∀ z : Circle, normal p q (z,0) = strand p q z) ∧
    (∀ x ∈ solid (1/2), value p q (normal p q x) = x.2 ∧ ‖(normal p q x).2‖ < 2) ∧
    (∃ h : ↥(solid (1/2)) ≃ₜ ↥(disk p q), ∀ x, (h x).val = normal p q x.val) ∧
    ∀ x, value p q x = 0 ↔ ∃ z, strand p q z = x

/-- Weighted rotations on both charts, with the binding longitude velocity
measured in turns. -/
def spin (p q : ℕ) (t : ℝ) (x : Point) : Point :=
  (cis (t/q) * x.1,(cis (t/p) : ℂ) * x.2)

def roll (b t : ℝ) (x : Point) : Point :=
  (cis (t * b) * x.1,(cis t : ℂ) * x.2)

abbrev Rotation_Stmt : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ t x,
    value p q (spin p q t x) = (cis t : ℂ) * value p q x ∧
    normal p q (roll (1/(p*q:ℝ)) t x) = spin p q t (normal p q x)

end Frontier.RudolphPatternChart
end
