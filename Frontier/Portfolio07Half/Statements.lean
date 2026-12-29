module

public import Frontier.Portfolio07Orientation.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.Portfolio07Half
open Canon Frontier.Review07LensCobordism Frontier.Neon07LensCobordism Frontier.Portfolio07Link
open scoped Manifold

abbrev inclusion (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] :=
  subtypeInclusion ((𝓡∂ 4).boundary W)

/-- An actual TOP fundamental chain with boundary an integral fundamental cycle. -/
abbrev BoundaryChain_Stmt : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W] [PathConnectedSpace (Boundary W)],
    RationallyAcyclic W → ∀ (n : ℕ) [NeZero n], (ZMod n ≃+ H₁ (Boundary W)) →
    ∃ (u : TwistedChains W ℤ 4) (ν : TwistedChains (Boundary W) ℤ 3),
      (∀ x, IsLocalGenerator ((𝓡∂ 4).boundary W) x u) ∧ Fundamental ν ∧
      (D W).boundary 3 u = pushTwisted ℤ (inclusion W) 3 ν

/-- Applies to every such cyclic boundary, independently of lens-space structure. -/
abbrev CyclicKernel_Stmt : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W] [PathConnectedSpace (Boundary W)],
    RationallyAcyclic W → ∀ (n : ℕ) [NeZero n] (μ : ZMod n ≃+ H₁ (Boundary W)),
    let i := (induced (inclusion W)).comp μ.toAddMonoidHom
    Nat.card i.ker * Nat.card i.ker = n

/-- The actual kernel is a metabolizer for the geometric linking form. -/
abbrev Metabolizer_Stmt : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W] [PathConnectedSpace (Boundary W)],
    RationallyAcyclic W → ∀ (n : ℕ) [NeZero n] (μ : ZMod n ≃+ H₁ (Boundary W)),
    let i := (induced (inclusion W)).comp μ.toAddMonoidHom
    ∃ (u : TwistedChains W ℤ 4) (ν : TwistedChains (Boundary W) ℤ 3)
      (q : ℕ) (hq : Nat.Coprime n q),
      (∀ x, IsLocalGenerator ((𝓡∂ 4).boundary W) x u) ∧ Fundamental ν ∧
      (D W).boundary 3 u = pushTwisted ℤ (inclusion W) 3 ν ∧ Realizes ν μ q hq ∧
      ∀ x, x ∈ i.ker ↔ ∀ y ∈ i.ker, (lensLinkingForm n q hq).form x y = 0

abbrev Half_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (μ : ZMod n ≃+ H₁ (Lens n)), HalfOrderKernel μ

abbrev Duality_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (μ : ZMod n ≃+ H₁ (Lens n)), DualityInput μ

abbrev Square_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n], Bounds n → ∃ m : ℕ, n = m * m

end Frontier.Portfolio07Half
