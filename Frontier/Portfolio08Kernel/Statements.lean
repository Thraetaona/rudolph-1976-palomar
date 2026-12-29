module

public import Frontier.Portfolio08Extension.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.Portfolio08Kernel

open Canon Frontier.Review07LensCobordism Frontier.Portfolio07Link
open Frontier.Portfolio02Characters Frontier.Portfolio08Link Frontier.Portfolio08Extension

variable (W : Type) [TopologicalSpace W]

abbrev B := ↥(manifoldBoundary 4 W)
abbrev inc := subtypeInclusion (manifoldBoundary 4 W)

/-- Unlike a rational ball, a cyclic cover of a disk exterior has a meridian. -/
def Middle : Prop := Subsingleton ↥((homology ℚ 2).obj (TopCat.of W))

def Orientation (u : TwistedChains W ℤ 4) : Prop :=
  (D W).boundary 3 u ∈ twistedWithin ℤ (manifoldBoundary 4 W) 3 ∧
  ∀ x, IsLocalGenerator (manifoldBoundary 4 W) x u

def ortho {A : Type} [AddCommGroup A] (l : A →+ A →+ QZ) (L : AddSubgroup A) : Prop :=
  ∀ x, x ∈ L ↔ ∀ y ∈ L, l x y = 0

/-- An oriented TOP filling induces a normalized cycle on its entire boundary. -/
abbrev Induced_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X],
    IsTopologicalManifoldWithBoundary 4 X → ∀ u, Orientation X u →
    ∃ ν : TwistedChains (B X) ℤ 3, Fundamental ν ∧
      (D X).boundary 3 u = pushTwisted ℤ (inc X) 3 ν

/-- On the full boundary torsion, the inclusion kernel is a metabolizer for
the geometric form. Neither the interior nor the boundary need have finite H₁. -/
abbrev Kernel_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
    [PathConnectedSpace (B X)], IsTopologicalManifoldWithBoundary 4 X → Middle X →
    ∀ u, Orientation X u → ∀ ν : TwistedChains (B X) ℤ 3, Fundamental ν →
      (D X).boundary 3 u = pushTwisted ℤ (inc X) 3 ν →
    ∀ (A : Type) [AddCommGroup A] [Finite A] (i : A →+ H₁ (B X)), Marks i →
    ∀ l, Geometric ν i l →
      let j := (induced (inc X)).comp i
      Function.Bijective l ∧ (∀ x y, l x y = l y x) ∧
      ortho l j.ker ∧ l.IsMetabolizer j.ker ∧ Nat.card j.range = Nat.card j.ker

/-- Quantify over the fundamental chain of the filling alone.
The boundary orientation and linking pairing are produced together. -/
abbrev Filling_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
    [PathConnectedSpace (B X)], IsTopologicalManifoldWithBoundary 4 X → Middle X →
    ∀ u, Orientation X u →
    ∀ (A : Type) [AddCommGroup A] [Finite A] (i : A →+ H₁ (B X)), Marks i →
      ∃ (ν : TwistedChains (B X) ℤ 3) (l : A →+ A →+ QZ),
        Fundamental ν ∧ (D X).boundary 3 u = pushTwisted ℤ (inc X) 3 ν ∧
        Geometric ν i l ∧ Function.Bijective l ∧ (∀ x y, l x y = l y x) ∧
        l.IsMetabolizer ((induced (inc X)).comp i).ker

end Frontier.Portfolio08Kernel
