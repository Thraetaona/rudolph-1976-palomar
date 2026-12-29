module

public import Frontier.RudolphPeriods.Statements
public import Mathlib.GroupTheory.PGroup

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRefined
open Frontier.RudolphSingular Frontier.RudolphPeriods Frontier.RudolphCharacters
  Frontier.RudolphLift Frontier.RudolphTransport Frontier.RudolphTower Frontier.RudolphWedge
noncomputable section

/-- Any set detecting ordinary characters detects all crossed characters into
the regular representation. No finite generation of the source is required. -/
abbrev Crossed_Stmt : Prop :=
  ∀ {D G : Type} [AddGroup D] [AddGroup G] [Finite G] (p : ℕ) [Fact p.Prime],
    (∀ g : G, p • g = 0) → ∀ α : D →+ G, Function.Surjective α →
    ∀ S : Set D, (∀ χ : D →+ ZMod p, (∀ a ∈ S, χ a = 0) → χ = 0) →
    ∀ c : D → G → ZMod p, (∀ a b g, c (a+b) g = c a g + c b (g + α a)) →
    (∀ a ∈ S, c a = 0) → ∀ a, c a = 0

abbrev Inherit_Stmt : Prop :=
  ∀ {D G : Type} [AddGroup D] [AddGroup G] [Finite G] (p : ℕ) [Fact p.Prime]
    [Finite (D →+ ZMod p)], (∀ g : G, p • g = 0) →
    ∀ α : D →+ G, Function.Surjective α → Finite (α.ker →+ ZMod p)

/-- At the actual second cover produced in the disk theorem. -/
abbrev Refined_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {x : X} [AddGroup.FG (Travel x)]
    {ρ : Travel x →+ ℤ} {t : Travel x} {Z : FiberBundleCore X X ℤ}
    (m : Meridian ρ t) (p : ℕ) [Fact p.Prime],
    let E := values ρ.ker p
    ∀ (T : E ≃ₗ[ZMod p] E) (M s : ℕ),
      let C := center T M s
      ∀ (U : C ≃ₗ[ZMod p] C) (B : E →+ E →+ C)
        (H : Refinement ρ t Z (action ρ T) (action ρ U) (abelian _ p ∘ strip m) B),
        let _ := H.add
        let _ := H.top
        (∀ g : H.l.ker, p • g = 0) →
        Finite (H.π.ker →+ ZMod p) ∧ Finite (H1 H.W.TotalSpace p) ∧
          Module.Finite (ZMod p) (H1 H.W.TotalSpace p)
end
end Frontier.RudolphRefined
