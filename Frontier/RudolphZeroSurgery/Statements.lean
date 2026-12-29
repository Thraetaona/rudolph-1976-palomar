module

public import Frontier.RudolphDiskGluing.Statements
public import Frontier.RudolphRimFill.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZeroSurgery
open Frontier.RudolphSmooth Frontier.RudolphZZNeat Frontier.RudolphTube
  Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing Frontier.RudolphSingular
  Frontier.RudolphCircle Frontier.RudolphMeridian FreeAddCommGroup Set
noncomputable section

/-- The circle bounding the new meridian disk is zero in integral
homology of the compact knot exterior itself. The old meridian freely
generates there, and also in the compact disk exterior. -/
def Slopes (e : OpenPartialHomeomorph E E) (a : ℝ) : Prop :=
  (∃ l : Edge ↥(outer e a), (∀ u, (l u).val = e ((turn u : ℂ),(a : ℂ))) ∧
    ∃ y : C₂ ↥(outer e a), boundary2 y = of l) ∧
  (∃ x : ↥(outer e a), ∃ t : Path x x,
    (∀ u, (t u).val = e (1,(a : ℂ) * angle true u)) ∧ Integral t) ∧
  ∀ s : Bool, ∃ x : ↥(exterior e a), ∃ t : Path x x,
    (∀ u, (t u).val = e (1,(a : ℂ) * angle s u)) ∧ Integral t

abbrev Slopes_Stmt : Prop :=
  ∀ k d, Disk k d → ∀ e r, Tube d e r → ∀ a, 0 < a → a < r → Slopes e a

abbrev Surgery_Stmt : Prop :=
  ∀ k d, Disk k d → ∃ d' e r, Neat k d' ∧ EqOn d' d circle1 ∧ Tube d' e r ∧
    ∀ a, 0 < a → a < r →
    IsCompact (exterior e a) ∧ exterior e a ⊆ complement d' ∧
    (fun z : ↥circle1 => e (coord a false (⟨0,by simp [disk2]⟩,z))) '' univ = k '' circle1 ∧
    Gluing e a false ∧ Gluing e a true ∧ Slopes e a

end
end Frontier.RudolphZeroSurgery
