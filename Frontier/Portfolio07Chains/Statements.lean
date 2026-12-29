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
namespace Frontier.Portfolio07Chains

open Canon Frontier.Review07LensCobordism Frontier.Neon07LensCobordism
open scoped Manifold

variable {X : Type} [TopologicalSpace X]

/-- The twist is fixed on all based loops, including the sign and generator conventions. -/
def Monodromy (h : Hur) (w : X) (ψ : AddChar (H₁ X) ℂ) (θ : EdgeTwist X ℂ) : Prop :=
  ∀ p : Path w w, (θ.val (Hurewicz.pathSimplex p) : ℂ) =
    ψ (Multiplicative.toAdd (h X w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))))

/-- Vanishing of twisted singular cohomology and homology in degrees zero and one. -/
def Low (θ : EdgeTwist X ℂ) : Prop :=
  (∀ v, θ.coboundary 0 v = 0 → v = 0) ∧
  (∀ z, θ.coboundary 1 z = 0 → ∃ v, θ.coboundary 0 v = z) ∧
  Function.Surjective (θ.boundary 0) ∧
  (∀ c, θ.boundary 0 c = 0 → ∃ d, θ.boundary 1 d = c)

/-- Vanishing of relative twisted singular homology in degrees three and four. -/
def HighRel (θ : EdgeTwist X ℂ) (B : Set X) : Prop :=
  ∀ j : ℕ, j = 2 ∨ j = 3 → ∀ z, θ.boundary j z ∈ twistedWithin ℂ B j →
    ∃ w, z - θ.boundary (j+1) w ∈ twistedWithin ℂ B (j+1)

/-- An actual orientation chain, in the local homology definition of an orientation. -/
def Oriented (X : Type) [TopologicalSpace X] : Prop :=
  ∃ μ : TwistedChains X ℂ 4,
    (EdgeTwist.trivial X ℂ).boundary 3 μ ∈ twistedWithin ℂ (manifoldBoundary 4 X) 3 ∧
    ∀ x, IsLocalGenerator (manifoldBoundary 4 X) x μ

abbrev Realize_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (h : Hur) (w : X)
    (ψ : AddChar (H₁ X) ℂ), ∃ θ, Monodromy h w ψ θ

/-- The finrank-minus-one definition cannot yield a spurious zero, even for arbitrary
nontrivial characters of a rationally acyclic TOP filling. -/
abbrev Comparison_Stmt : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W] (h : Hur) (w : W)
    (ψ : AddChar (H₁ W) ℂ) (θ : EdgeTwist W ℂ), IsHurewicz h → RationallyAcyclic W →
    ψ ≠ 1 → firstTwisted h w ψ = 0 → Monodromy h w ψ θ → Low θ ∧ Low θ.inv

/-- For an oriented TOP manifold, the two high relative groups consequently vanish. -/
abbrev Relative_Stmt : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] (θ : EdgeTwist W ℂ),
    Oriented W → Low θ.inv → HighRel θ (manifoldBoundary 4 W)

/-- The character from the L(16,1) selection realized on singular chains simultaneously
on the putative TOP filling and by pullback on its actual marked boundary. -/
abbrev Witness_Stmt : Prop :=
  ∃ (h : Hur) (μ : ZMod 16 ≃+ H₁ (Lens 16)), IsHurewicz h ∧ IsLensMarking 16 h μ ∧
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W], RationallyAcyclic W →
  ∀ e : Lens 16 ≃ₜ Boundary W,
    let f : C(Lens 16,W) := ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩
    let w := f (lensBasePt 16)
    ∃ (ψ : AddChar (H₁ W) ℂ) (θ : EdgeTwist W ℂ),
      Primary 2 ψ ∧ ψ ≠ 1 ∧ (∀ x, ψ (MarkedMap e μ x) = label 8 x) ∧
      firstTwisted h w ψ = 0 ∧ Monodromy h w ψ θ ∧
      (θ.val (Hurewicz.pathSimplex ((lensDeckLoop 16).map f.continuous)) : ℂ) = label 8 (1 : ZMod 16) ∧
      Low θ ∧ Low θ.inv ∧ Low (θ.comap f) ∧ Low (θ.comap f).inv ∧
      (Oriented W → HighRel θ (manifoldBoundary 4 W))

end Frontier.Portfolio07Chains
