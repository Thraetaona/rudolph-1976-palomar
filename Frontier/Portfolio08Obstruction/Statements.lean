module

public import Frontier.Portfolio08Kernel.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.Portfolio08Obstruction
open Canon Frontier.Review07LensCobordism Frontier.Review02Levine
open Frontier.Portfolio02Characters Frontier.Portfolio07Link Frontier.Portfolio08Link
open Frontier.Portfolio08Extension Frontier.Portfolio08Kernel FurtherTheory.CassonGordonTau

variable {H X : Type} [AddCommGroup H] [TopologicalSpace X]

abbrev Four (H : Type) := Fin 4 → H

def torsion (e : (ℤ × Four H) ≃+ H₁ (B X)) : Four H →+ H₁ (B X) :=
  e.toAddMonoidHom.comp (AddMonoidHom.inr ℤ _)

/-- In the given splitting, different summands are orthogonal and the four
restrictions coincide. No cyclicity, order or radical hypotheses on the form. -/
def Blocks (l : Four H →+ Four H →+ QZ) : Prop :=
  ∀ (r s : Fin 4) (x y : H), l (Pi.single r x) (Pi.single s y) =
    if r = s then l (Pi.single 0 x) (Pi.single 0 y) else 0

/-- Equality includes every free meridian coordinate and every torsion coordinate. -/
def Extension (e : (ℤ × Four H) ≃+ H₁ (B X)) (m : ℕ)
    (φ : Fin 4 → H →+ ZMod (3^m)) : Prop :=
  ∃ (k : ℕ) (ψ : H₁ X →+ ZMod (3^k)), m ≤ k ∧
    ∀ z v, fraction (3^k) (ψ (induced (inc X) (e (z,v)))) =
      fraction (3^m) (∑ j, φ j (v j))

def Copies (e : (ℤ × Four H) ≃+ H₁ (B X)) (l : H →+ H →+ QZ) (m : ℕ) : Prop :=
  ∃ (a : ℕ) (I Y : Type) (_ : Fintype I) (_ : Fintype Y),
    0 < a ∧ Nonempty I ∧ Nonempty Y ∧
    ∃ (x : Y → H) (χ : Y → H →+ ZMod (3^m)) (s : I × Fin 4 ≃ Fin (3^a) × Y),
      (∀ y, Represents l (χ y) (x y)) ∧
      (∀ i, Extension e m (fun j => χ (s (i,j)).2)) ∧ (∑ y, l (x y) (x y)) ≠ 0

def Detects (e : (ℤ × Four H) ≃+ H₁ (B X)) (l : H →+ H →+ QZ) (m : ℕ) : Prop :=
  ∀ (c : ℤ), IsCoprime c 3 → ∀ h : (H →+ ZMod (3^m)) → ℚ,
    (∀ χ x, Represents l χ x → (h χ : QZ) = c • l x x) →
    ∃ φ, Extension e m φ ∧ ∑ j, h (φ j) ≠ 0

abbrev Restrictions_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X],
    IsTopologicalManifoldWithBoundary 4 X →
    ∀ (H : Type) [AddCommGroup H] [Finite H] (e : (ℤ × Four H) ≃+ H₁ (B X))
      (t : H₁ X →+ ℤ), t (induced (inc X) (e (1,0))) = 1 →
      ∀ (m : ℕ) (φ : Fin 4 → H →+ ZMod (3^m)),
        Extension e m φ ↔ Kills ((induced (inc X)).comp (torsion e)).ker φ

/-- A geometric obstruction on an oriented TOP filling of the lifted surgery.
The linking, actual kernel and all primary extensions are derived from the same space. -/
abbrev Obstruction_Stmt : Prop :=
  Seifert.five.Four ∧ ∀ V : Seifert, V.Related Seifert.five →
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
    [PathConnectedSpace (B X)], IsTopologicalManifoldWithBoundary 4 X → Middle X →
    ∀ u, Orientation X u →
    ∀ (H : Type) [AddCommGroup H] [Finite H], Nat.card H = V.det →
    ∀ (e : (ℤ × Four H) ≃+ H₁ (B X)) (t : H₁ X →+ ℤ),
      t (induced (inc X) (e (1,0))) = 1 →
      (∀ ν : TwistedChains (B X) ℤ 3, Fundamental ν →
        (D X).boundary 3 u = pushTwisted ℤ (inc X) 3 ν →
        ∀ b, Geometric ν (torsion e) b → Blocks b) →
      ∃ (ν : TwistedChains (B X) ℤ 3) (l : H →+ H →+ QZ),
        Fundamental ν ∧ (D X).boundary 3 u = pushTwisted ℤ (inc X) 3 ν ∧
        Geometric ν (torsion e) (full l) ∧ (∀ x y, l x y = l y x) ∧
        (∀ x, (∀ y, l x y = 0) → x = 0) ∧
        (full l).IsMetabolizer ((induced (inc X)).comp (torsion e)).ker ∧
        Copies e l (multiplicity 3 V.det) ∧ Detects e l (multiplicity 3 V.det)

end Frontier.Portfolio08Obstruction
