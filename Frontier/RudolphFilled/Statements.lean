module

public import Frontier.RudolphDiskExterior.Statements
public import Frontier.RudolphRimFill.Statements
public import Frontier.RudolphCompact.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFilled
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphSingular Frontier.RudolphMeridian Frontier.RudolphCircle
  Frontier.RudolphSpace Frontier.RudolphSmoothBoundary FreeAddCommGroup Set
open scoped unitInterval
noncomputable section

def K (d : Loop) (e : OpenPartialHomeomorph E E) (a : ℝ) : Set ↥(complement d) :=
  Subtype.val ⁻¹' RudolphDiskExterior.exterior e a

def full (d : Loop) (e : OpenPartialHomeomorph E E) (a : ℝ) : Set ↥(complement d) :=
  Subtype.val ⁻¹' frontier (RudolphDiskExterior.exterior e a)

abbrev Body_Stmt : Prop :=
  ∀ xs k d, HasSum xs k → Disk k d → ∀ e r, Tube d e r → ∀ a, 0 < a → a < r →
    IsCompact (K d e a) ∧ IsCompact (full d e a) ∧ full d e a ⊆ K d e a ∧
    IsPathConnected (full d e a) ∧ (∀ x : ↥(complement d), AddGroup.FG (Travel x)) ∧
    ∀ {G : Type} [AddGroup G] [TopologicalSpace G] {x : ↥(complement d)}
      {π : Travel x →+ G} {W : FiberBundleCore ↥(complement d) ↥(complement d) G},
      Regular π W → IsPathConnected (W.proj ⁻¹' K d e a)

abbrev Framing_Stmt : Prop :=
  ∀ k d, Disk k d → ∀ e r, Tube d e r → ∀ a, 0 < a → a < r →
    ∃ l : Edge ↥(outer e a), (∀ u, (l u).val = e ((turn u : ℂ),(a : ℂ))) ∧
      ∃ y : C₂ ↥(outer e a), boundary2 y = of l

abbrev Integral_Stmt : Prop :=
  ∀ d e r, Tube d e r → ∀ a, 0 < a → a < r →
    ∃ x : ↥(K d e a), x.val ∈ rim d ∩ full d e a ∧ x.val.val = e (1,(a : ℂ)) ∧
      ∀ s : Bool, ∃ t : Path x x, (∀ u, (t u).val.val = e (1,(a : ℂ) * angle s u)) ∧
        (∀ u, (t u).val ∈ rim d ∩ full d e a) ∧ Integral t ∧ Integral (t.map continuous_subtype_val)

abbrev Cyclic_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {x : X} (A : Set X), IsPathConnected A → x ∈ A →
    ∀ (t : Path x x), (∀ u, t u ∈ A) → ∀ {π : Travel x →+ ℤ} {Z : FiberBundleCore X X ℤ},
    Regular π Z → π (cls t) = 1 → IsPathConnected (Z.proj ⁻¹' A)

end
end Frontier.RudolphFilled
