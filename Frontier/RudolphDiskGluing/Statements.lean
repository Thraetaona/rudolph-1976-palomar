module

public import Frontier.RudolphDiskExterior.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDiskGluing
open Frontier.RudolphSmooth Frontier.RudolphZZNeat Frontier.RudolphTube
  Frontier.RudolphDiskExterior Set
noncomputable section

abbrev Solid := ↥disk2 × ↥circle1
abbrev Pieces (e : OpenPartialHomeomorph E E) (a : ℝ) := ↥(outer e a) ⊕ Solid

/-- In both fillings a meridian of the solid torus varies its first
parameter. It runs in the normal circle before surgery, and in the
disk boundary after surgery. -/
def coord (a : ℝ) (after : Bool) (p : Solid) : E :=
  if after then (p.1.val,a • p.2.val) else (p.2.val,a • p.1.val)

/-- Only the stated pairs on the attaching torus generate the quotient.
There are no other generating relations. -/
def attach (e : OpenPartialHomeomorph E E) (a : ℝ) (after : Bool) (s t : Pieces e a) : Prop :=
  ∃ (x : ↥(outer e a)) (p : Solid), p.1.val ∈ circle1 ∧
    x.val = e (coord a after p) ∧ s = .inl x ∧ t = .inr p

def Gluing (e : OpenPartialHomeomorph E E) (a : ℝ) (after : Bool) : Prop :=
  ∃ Φ : Quot (attach e a after) ≃ₜ ↥(if after then frontier (exterior e a) else sphere3),
    (∀ x, (Φ (Quot.mk _ (.inl x))).val = x.val) ∧
    ∀ p, (Φ (Quot.mk _ (.inr p))).val = e (coord a after p)

abbrev Gluing_Stmt : Prop :=
  ∀ d e r, Tube d e r → ∀ a, 0 < a → a < r → ∀ b, Gluing e a b

/-- Both identifications for the same compact exterior, with the
pre-surgery solid-torus core exactly the original knot. -/
abbrev Disk_Stmt : Prop :=
  ∀ k d, Disk k d → ∃ d' e r, Neat k d' ∧ EqOn d' d circle1 ∧ Tube d' e r ∧
    ∀ a, 0 < a → a < r →
    IsCompact (exterior e a) ∧ exterior e a ⊆ complement d' ∧
    (fun z : ↥circle1 => e (coord a false (⟨0,by simp [disk2]⟩,z))) '' univ = k '' circle1 ∧
    Gluing e a false ∧ Gluing e a true

end
end Frontier.RudolphDiskGluing
