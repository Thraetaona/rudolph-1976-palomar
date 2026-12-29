module

public import Frontier.Portfolio07Top.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
namespace Frontier.Portfolio07Link

open Canon Finsupp Frontier.Review07LensCobordism Frontier.Neon07LensCobordism

variable {X : Type} [TopologicalSpace X] {n : ℕ}

abbrev D (X : Type) [TopologicalSpace X] := EdgeTwist.trivial X ℤ
abbrev Cycles (X : Type) [TopologicalSpace X] := LinearMap.ker ((D X).boundary 0)

/-- Coordinate in the actual integral singular homology of a space. -/
def cls : Cycles X →+ H₁ X :=
  (cycleClass X 0).comp {
    toFun z := ⟨ofTwistedInt 1 z.val, by
      change singularBoundary X 0 _ = 0
      rw [singularBoundary_ofTwistedInt, show chainBoundary X ℤ 0 z.val = 0 from z.prop, map_zero]⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' _ _ := Subtype.ext (map_add _ _ _) }

/-- A normalized orientation on a closed topological three-manifold. -/
def Fundamental (ν : TwistedChains X ℤ 3) : Prop :=
  IsTopologicalManifoldWithBoundary 3 X ∧ manifoldBoundary 3 X = ∅ ∧
  (D X).boundary 2 ν = 0 ∧ ∀ x, IsLocalGenerator (∅ : Set X) x ν

/-- Integral cochain g representing an inverse Bockstein for the Poincaré dual
of x. The actual rational cochain is g/n. -/
def Dual (ν : TwistedChains X ℤ 3) (n : ℕ) (x : H₁ X) (g : SingularSimplex X 1 → ℤ) : Prop :=
  ∃ η : SingularSimplex X 2 → ℤ, (D X).coboundary 2 η = 0 ∧
    (D X).coboundary 1 g = (n : ℤ) • η ∧
    ∃ c : Cycles X, c.val = (D X).cap (show 2 + 1 = 3 from rfl) η ν ∧ cls c = x

/-- The linking value for every cycle representative and every dual cochain,
in the specified cap convention. Both kinds of representatives must exist. -/
def Realizes [NeZero n] (ν : TwistedChains X ℤ 3) (μ : ZMod n ≃+ H₁ X)
    (q : ℕ) (hq : Nat.Coprime n q) : Prop :=
  Function.Surjective (cls (X := X)) ∧
  (∀ x, ∃ g, Dual ν n (μ x) g) ∧
  ∀ x g, Dual ν n (μ x) g → ∀ c : Cycles X,
    (lensLinkingForm n q hq).form x (μ.symm (cls c)) =
      QuotientAddGroup.mk (((linearCombination ℤ g c.val : ℤ) : ℚ) / (n : ℚ))

abbrev Independence_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ν : TwistedChains X ℤ 3), Fundamental ν →
    ∀ (n : ℕ) [NeZero n] (_μ : ZMod n ≃+ H₁ X) (x : H₁ X) (g f : SingularSimplex X 1 → ℤ),
      Dual ν n x g → Dual ν n x f → ∀ c : Cycles X,
      ((linearCombination ℤ g c.val : ℤ) : ZMod n) = ((linearCombination ℤ f c.val : ℤ) : ZMod n)

abbrev Cyclic_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [PathConnectedSpace X]
    (ν : TwistedChains X ℤ 3), Fundamental ν →
    ∀ (n : ℕ) [NeZero n] (μ : ZMod n ≃+ H₁ X),
    ∃ (q : ℕ) (hq : Nat.Coprime n q), Realizes ν μ q hq ∧
      ((lensLinkingForm n q hq).IsMetabolic ↔ ∃ m : ℕ, n = m * m)

/-- Applied to any closed oriented TOP model of the given lens space. -/
abbrev LensSixteen_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ν : TwistedChains X ℤ 3), Fundamental ν → ∀ e : Lens 16 ≃ₜ X,
    ∃ (h : Hur) (μ : ZMod 16 ≃+ H₁ (Lens 16)) (m : ZMod 16 ≃+ H₁ X)
      (q : ℕ) (hq : Nat.Coprime 16 q), IsHurewicz h ∧ IsLensMarking 16 h μ ∧
      (∀ x, m x = induced (⟨e, e.continuous⟩ : C(Lens 16, X)) (μ x)) ∧
      Realizes ν m q hq ∧ (lensLinkingForm 16 q hq).IsMetabolic

end Frontier.Portfolio07Link
