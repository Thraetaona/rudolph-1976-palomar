module

public import Frontier.RudolphTube.Statements
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDiskExterior
open Frontier.RudolphSmooth Frontier.RudolphTube Set
noncomputable section

/-- Remove an ambient open region. Intersecting this region with the
closed ball removes the open-radius tube over the entire closed disk. -/
def hollow (e : OpenPartialHomeomorph E E) (a : ℝ) :=
  e '' (e.source ∩ {p | ‖p.2‖ < a})

def exterior (e : OpenPartialHomeomorph E E) (a : ℝ) := ball4 \ hollow e a

def outer (e : OpenPartialHomeomorph E E) (a : ℝ) := sphere3 \ hollow e a

def wall (e : OpenPartialHomeomorph E E) (a : ℝ) :=
  e '' (disk2 ×ˢ Metric.sphere (0 : ℂ) a)

def seam (e : OpenPartialHomeomorph E E) (a : ℝ) :=
  e '' (circle1 ×ˢ Metric.sphere (0 : ℂ) a)

/-- The entire frontier in the ambient four-space. The framed solid torus
is parametrized by the original disk parameter and a unit normal. -/
abbrev Boundary_Stmt : Prop :=
  ∀ d e r, Tube d e r → ∀ a, 0 < a → a < r →
    IsOpen (hollow e a) ∧ IsCompact (exterior e a) ∧ exterior e a ⊆ complement d ∧
    frontier (exterior e a) = outer e a ∪ wall e a ∧
    outer e a ∩ wall e a = seam e a ∧
    ∃ Φ : (↥disk2 × ↥circle1) ≃ₜ ↥(wall e a),
      ∀ u, (Φ u).val = e (u.1.val, a • u.2.val)

/-- Relative frontiers, keeping track of the attaching torus on the
sphere as well as the new wall on the ball. -/
abbrev Relative_Stmt : Prop :=
  ∀ d e r, Tube d e r → ∀ a, 0 < a → a < r →
    frontier ((Subtype.val : ↥ball4 → E) ⁻¹' exterior e a) =
      (Subtype.val : ↥ball4 → E) ⁻¹' wall e a ∧
    frontier ((Subtype.val : ↥sphere3 → E) ⁻¹' outer e a) =
      (Subtype.val : ↥sphere3 → E) ⁻¹' seam e a

/-- Strong deformation of the actual complement onto the exterior,
restricting on the sphere to the corresponding knot-exterior deformation. -/
abbrev Retract_Stmt : Prop :=
  ∀ d e r, Tube d e r → ∀ a, 0 < a → a < r →
    ∃ H : C(unitInterval × ↥(complement d), ↥(complement d)),
      (∀ x, H (0,x) = x) ∧ (∀ x, (H (1,x)).val ∈ exterior e a) ∧
      (∀ t x, x.val ∈ exterior e a → H (t,x) = x) ∧
      (∀ t x, (H (t,x)).val ∈ sphere3 ↔ x.val ∈ sphere3)

end
end Frontier.RudolphDiskExterior
