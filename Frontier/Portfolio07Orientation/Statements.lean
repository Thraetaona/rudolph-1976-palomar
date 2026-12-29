module

public import Frontier.Portfolio07Prism.Proofs
public import Frontier.Portfolio07Link.Proofs
public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteGeneration

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
namespace Frontier.Portfolio07Orientation
open Canon Frontier.Review07LensCobordism Frontier.Neon07LensCobordism
open Frontier.Portfolio07Chains Frontier.Portfolio07Prism Frontier.Portfolio07Link
open scoped Manifold

/-- No finite triangulation is supplied. -/
abbrev FiniteTwist_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (m : ℕ) [NeZero m], IsTopologicalManifoldWithBoundary m X →
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (θ : EdgeTwist X R) (k : ℕ),
      Module.Finite R (θ.Homology Set.univ k)

/-- A closed topological three-manifold of finite cyclic first homology
carries an integral fundamental cycle even at the prime two. -/
abbrev Closed_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [PathConnectedSpace X],
    IsTopologicalManifoldWithBoundary 3 X → manifoldBoundary 3 X = ∅ →
    ∀ (n : ℕ) [NeZero n], (ZMod n ≃+ H₁ X) → ∃ ν : TwistedChains X ℤ 3, Fundamental ν

/-- The locked filling hypotheses alone supply oriented integral fundamental
chains on the boundary and the filling. -/
abbrev Filling_Stmt : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W] [PathConnectedSpace (Boundary W)],
    RationallyAcyclic W → ∀ (n : ℕ) [NeZero n], (ZMod n ≃+ H₁ (Boundary W)) →
    (∃ ν : TwistedChains (Boundary W) ℤ 3, Fundamental ν) ∧
    (∃ μ : TwistedChains W ℤ 4,
      (D W).boundary 3 μ ∈ twistedWithin ℤ (manifoldBoundary 4 W) 3 ∧
      ∀ x, IsLocalGenerator (manifoldBoundary 4 W) x μ) ∧ Oriented W

/-- No orientation or signature hypothesis. The middle twisted homology is
finite dimensional. The other four degrees vanish. The linked boundary form
is computed via the actual geometric Bockstein in the same marking. -/
abbrev Actual_Stmt : Prop :=
  ∃ (h : Hur) (μ : ZMod 16 ≃+ H₁ (Lens 16)), IsHurewicz h ∧ IsLensMarking 16 h μ ∧
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W], RationallyAcyclic W →
  ∀ e : Lens 16 ≃ₜ Boundary W,
    let f : C(Lens 16,W) := ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩
    let w := f (lensBasePt 16)
    Oriented W ∧
    (∃ (ν : TwistedChains (Boundary W) ℤ 3) (m : ZMod 16 ≃+ H₁ (Boundary W))
      (q : ℕ) (hq : Nat.Coprime 16 q),
      Fundamental ν ∧ (∀ x, m x = induced (⟨e, e.continuous⟩ : C(Lens 16,Boundary W)) (μ x)) ∧
      Realizes ν m q hq ∧ (lensLinkingForm 16 q hq).IsMetabolic) ∧
    ∃ (ψ : AddChar (H₁ W) ℂ) (θ : EdgeTwist W ℂ),
      Primary 2 ψ ∧ ψ ≠ 1 ∧ (∀ x, ψ (MarkedMap e μ x) = label 8 x) ∧
      firstTwisted h w ψ = 0 ∧ Monodromy h w ψ θ ∧ Low θ ∧ Low θ.inv ∧
      Contracts (θ.comap f) ∧ SameRelative θ (manifoldBoundary 4 W) ∧
      FiniteDimensional ℂ (θ.Homology Set.univ 2) ∧
      (∀ j : ℕ, j = 2 ∨ j = 3 → ∀ c, θ.boundary j c = 0 → ∃ u, θ.boundary (j+1) u = c)

end Frontier.Portfolio07Orientation
