module

public import Frontier.RudolphMeridian.Statements
public import Frontier.RudolphMayer.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRimFill
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphSingular
  Frontier.RudolphCircle Frontier.RudolphMeridian Frontier.RudolphSmoothBoundary
  FreeAddCommGroup Set
open scoped unitInterval
noncomputable section

/-- The disk circle bundle's constant normal section restricted to the
boundary is null homologous in the knot complement in the sphere itself. -/
abbrev Longitude_Stmt : Prop :=
  ∀ k d, Disk k d → ∀ e r, Tube d e r → ∀ a : ℝ, 0 < a → a < r →
    ∃ l : Edge ↥(rim d), (∀ u, (l u).val.val = e ((turn u : ℂ),(a : ℂ))) ∧
      ∃ y : C₂ ↥(rim d), boundary2 y = of l

/-- The same meridian in the rim and in the disk complement. -/
abbrev Rim_Stmt : Prop :=
  ∀ k d, Disk k d → ∀ e r, Tube d e r → ∀ a : ℝ, 0 < a → a < r →
    ∃ x : ↥(rim d), ∃ t : Path x x,
      (∀ u, (t u).val.val = e (1,(a : ℂ) * angle true u)) ∧ Integral t

/-- On integral singular one-cycles the inclusion into the ball complement
reflects null homology, including arbitrary finite sums. -/
abbrev Reflect_Stmt : Prop :=
  ∀ k d, Disk k d → ∀ e r, Tube d e r →
    ∀ c : C₁ ↥(rim d), boundary1 c = 0 →
      (∃ y, boundary2 y = push₁ (RudolphSmall.incl (rim d)) c) → ∃ y, boundary2 y = c

end
end Frontier.RudolphRimFill
