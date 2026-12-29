module

public import Frontier.RudolphCocycles.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphOuterH1
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphSingular
  Frontier.RudolphSpace Frontier.RudolphCocycles Frontier.RudolphLift
open scoped unitInterval
noncomputable section

/-- The inverse image of the entire compact knot exterior. No assumption
on the image of its fundamental group in the deck group is made. -/
abbrev Outer_Stmt : Prop :=
  ∀ {k d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ},
    Disk k d → Tube d e r → 0 < a → a < r →
    let A : Set ↥(complement d) := {z | z.val ∈ RudolphDiskExterior.outer e a}
    IsPathConnected A → (∀ y : ↥A, AddGroup.FG (Travel y)) →
    ∀ {x : ↥(complement d)}, x ∈ A → ∀ t : Path x x, (∀ u, t u ∈ A) → Integral t →
    ∀ {G : Type} [AddGroup G] [TopologicalSpace G] {π : Travel x →+ G}
      {W : FiberBundleCore ↥(complement d) ↥(complement d) G}, Regular π W →
    ∀ (l : G →+ ℤ) [Finite l.ker], l (π (cls t)) = 1 →
    ∀ (p : ℕ) [Fact p.Prime], (∀ g : l.ker, p • g = 0) →
      Module.Finite (ZMod p) (H1 (ZMod p) ↥(W.proj ⁻¹' A)) ∧
      Module.Finite ℝ (H1 ℝ ↥(W.proj ⁻¹' A))

end
end Frontier.RudolphOuterH1
