module

public import Frontier.Portfolio07Half.Proofs
public import Frontier.Portfolio02Characters.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.Portfolio08Link
open Canon Finsupp Frontier.Review07LensCobordism Frontier.Portfolio07Link
open Frontier.Portfolio02Characters

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]

/-- The inverse Bockstein evaluated on an integral one-chain. -/
def value (n : ℕ) (g : SingularSimplex X 1 → ℤ) (c : TwistedChains X ℤ 1) : QZ :=
  QuotientAddGroup.mk (((linearCombination ℤ g c : ℤ) : ℚ) / (n : ℚ))

/-- Integral representative of the cap product, in the convention used by Dual. -/
def capOne (η : SingularSimplex X 2 → ℤ) (ν : TwistedChains X ℤ 3) :=
  (D X).cap (show 2 + 1 = 3 from rfl) η ν

/-- A pairing pulled back by any marking of a finite subgroup. In particular
the full H₁ of a lifted zero surgery need not be torsion. -/
def Geometric (ν : TwistedChains X ℤ 3) (i : A →+ H₁ X) (l : A →+ A →+ QZ) : Prop :=
  Function.Surjective (cls (X := X)) ∧
  (∀ x, ∃ g, Dual ν (Nat.card A) (i x) g) ∧
  ∀ (x y : A) (n : ℕ), 0 < n → ∀ g, Dual ν n (i x) g →
    ∀ c : Cycles X, cls c = i y → l x y = value n g c.val

/-- Symmetry before passing to homology. The cochain denominators can differ. -/
abbrev Exchange_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (ν : TwistedChains X ℤ 3), (D X).boundary 2 ν = 0 →
    ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ (f g : SingularSimplex X 1 → ℤ) (η ξ : SingularSimplex X 2 → ℤ),
      (D X).coboundary 1 f = (n : ℤ) • η → (D X).coboundary 1 g = (m : ℤ) • ξ →
      value n f (capOne ξ ν) = value m g (capOne η ν)

/-- Poincaré duality supplies an inverse Bockstein at every annihilator. -/
abbrev Duality_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ν : TwistedChains X ℤ 3), Fundamental ν →
    ∀ (n : ℕ) (x : H₁ X), n • x = 0 → ∃ g, Dual ν n x g

/-- Every inverse Bockstein gives the same value on every torsion cycle.
This includes points of the group with nonmaximal order. -/
abbrev Linking_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ν : TwistedChains X ℤ 3), Fundamental ν →
    ∀ (A : Type) [AddCommGroup A] [Finite A] (i : A →+ H₁ X),
      ∃ l : A →+ A →+ QZ, Geometric ν i l ∧ (∀ x y, l x y = l y x) ∧
        ∀ f, Geometric ν i f → f = l

end Frontier.Portfolio08Link
