module

public import Frontier.RudolphFilled.Statements
public import Frontier.RudolphDiskGluing.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphMeridianLog
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphSingular
  Frontier.RudolphSmoothBoundary Frontier.RudolphFilled
open scoped unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {x : X}

/-- A single edge in the subset detects the existence of continuous real
arguments for arbitrary continuous circle-valued functions there. -/
def Tests (A : Set X) (t : Path x x) (ht : ∀ u, t u ∈ A) : Prop :=
  ∀ (f : C(↥A,Circle)) (v : C(I,ℝ)),
    (∀ u, Circle.exp (v u) = f ⟨t u,ht u⟩) →
    (v 1 = v 0 ↔ ∃ g : C(↥A,ℝ), ∀ z, Circle.exp (g z) = f z)

/-- There is no fundamental group surjectivity or bundle hypothesis.
The loop can be either orientation, or any other generator lying on both pieces. -/
abbrev Test_Stmt : Prop :=
  ∀ xs k d, HasSum xs k → Disk k d → ∀ e r, Tube d e r → ∀ a, 0 < a → a < r →
    ∀ (x : ↥(complement d)) (t : Path x x), Integral t →
    ∀ ht : ∀ u, t u ∈ rim d ∩ full d e a, Tests (full d e a) t (fun u => (ht u).2)

end
end Frontier.RudolphMeridianLog
