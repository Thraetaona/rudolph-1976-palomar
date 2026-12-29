module

public import Frontier.Portfolio08Link.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.Portfolio08Extension
open Canon Frontier.Review07LensCobordism Frontier.Portfolio07Link
open Frontier.Portfolio02Characters Frontier.Portfolio08Link FurtherTheory.CassonGordonTau

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]

/-- Mark the entire torsion group. A free part of arbitrary rank is allowed. -/
def Marks {G : Type} [AddCommGroup G] (i : A →+ G) : Prop :=
  Function.Injective i ∧ ∀ (n : ℕ), 0 < n → ∀ x, n • x = 0 → ∃ a, i a = x

abbrev Generation_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℕ) [NeZero d], IsTopologicalManifoldWithBoundary d X → AddGroup.FG (H₁ X)

/-- Extend over a possibly infinite finitely generated group. Keep the order
a power of three, and normalize the primitive time generator to zero. -/
abbrev Primary_Stmt : Prop :=
  ∀ (A G : Type) [AddCommGroup A] [Finite A] [AddCommGroup G] [AddGroup.FG G]
    (u : A →+ G) (t : G →+ ℤ) (μ : G), t μ = 1 →
    ∀ (m : ℕ) (χ : A →+ ZMod (3^m)), u.ker ≤ χ.ker →
      ∃ (k : ℕ) (ψ : G →+ ZMod (3^k)), m ≤ k ∧ ψ μ = 0 ∧
        ∀ a, fraction (3^k) (ψ (u a)) = fraction (3^m) (χ a)

/-- The full geometric linking map is an isomorphism to the finite dual. -/
abbrev Perfect_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [PathConnectedSpace X]
    (ν : TwistedChains X ℤ 3), Fundamental ν →
    ∀ (A : Type) [AddCommGroup A] [Finite A] (i : A →+ H₁ X), Marks i →
      ∀ l, Geometric ν i l → Function.Bijective l ∧ (∀ x y, l x y = l y x)

end Frontier.Portfolio08Extension
