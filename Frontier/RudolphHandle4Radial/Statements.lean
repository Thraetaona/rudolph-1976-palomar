module

public import Frontier.RudolphHandle4Tests.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Radial

open Complex

def line (p q : ℕ) (s : I) (x : Circle) : ℂ :=
  ((1-(s:ℝ):ℝ):ℂ) * (1+(x:ℂ)^q) + (s:ℝ) * (4:ℂ)^p

def ray (p q : ℕ) (s : I) (x : Circle) : Point :=
  (x,(line p q s x)^((p:ℂ)⁻¹))

def rootSection (p q : ℕ) (x : Circle) : Point :=
  (x,(1+(x:ℂ)^q)^((p:ℂ)⁻¹))

abbrev Guard_Stmt : Prop :=
  ∀ {p q : ℕ}, 2 ≤ p → ∀ s x,
    ‖(ray p q s x).2‖ ≤ 4 ∧ 1 ≤ (value p q (ray p q s x)).re

/-- From the principal branch to the companion longitude, remaining in
the single rigid page, even in the transition region of the cutoff. -/
abbrev Slide_Stmt : Prop :=
  ∀ {p q : ℕ}, 2 ≤ p → 0 < q →
    ∃ F : C(I × Circle,↥(shell p q)),
      (∀ x, (F (0,x)).val = rootSection p q x) ∧
      (∀ x, (F (1,x)).val = (x,4)) ∧
      ∀ u, direction (value p q (F u).val) = 1 ∧ 1 ≤ ‖value p q (F u).val‖

end Frontier.RudolphHandle4Radial
end
