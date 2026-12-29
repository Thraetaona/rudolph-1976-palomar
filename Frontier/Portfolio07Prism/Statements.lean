module

public import Frontier.Portfolio07Chains.Proofs
public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
namespace Frontier.Portfolio07Prism

open Canon Frontier.Review07LensCobordism Frontier.Neon07LensCobordism
open Frontier.Portfolio07Chains
open scoped Manifold
variable {X : Type} [TopologicalSpace X]

/-- A linear contraction of the full twisted singular chain complex. -/
def Contracts (θ : EdgeTwist X ℂ) : Prop :=
  ∃ P : ∀ n, TwistedChains X ℂ n →ₗ[ℂ] TwistedChains X ℂ (n+1),
    (∀ c, θ.boundary 0 (P 0 c) = c) ∧
    ∀ n c, θ.boundary (n+1) (P (n+1) c) + P n (θ.boundary n c) = c

/-- The orbit of a point during a homotopy parametrized on the real line. -/
def orbit (F : C(X × ℝ, X)) (x : X) : SingularSimplex X 1 :=
  ⟨fun t => F (x,t.val 1), F.continuous.comp (continuous_const.prodMk
    ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val))⟩

/-- A loop of maps based at the identity with one nontrivial orbit
gives an explicit contraction, with no finite type or manifold hypothesis. -/
abbrev Orbit_Stmt : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (θ : EdgeTwist X ℂ)
    (F : C(X × ℝ, X)), (∀ x, F (x,0) = x) → (∀ x, F (x,1) = x) →
    ∀ x, θ.val (orbit F x) ≠ 1 → Contracts θ

abbrev Lens_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (θ : EdgeTwist (Lens n) ℂ),
    θ.val (Hurewicz.pathSimplex (lensDeckLoop n)) ≠ 1 → Contracts θ

/-- Chain criteria for the natural map of absolute to relative homology to be
surjective and injective in every positive degree. -/
def SameRelative (θ : EdgeTwist X ℂ) (B : Set X) : Prop :=
  ∀ j : ℕ, (∀ z, θ.boundary j z ∈ twistedWithin ℂ B j →
      ∃ c, θ.boundary j c = 0 ∧ z - c ∈ twistedWithin ℂ B (j+1)) ∧
    (∀ c, θ.boundary j c = 0 →
      (∃ u, c - θ.boundary (j+1) u ∈ twistedWithin ℂ B (j+1)) →
      ∃ u, θ.boundary (j+1) u = c)

abbrev Pair_Stmt : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (θ : EdgeTwist X ℂ)
    (f : C(Y,X)), Topology.IsEmbedding f → Contracts (θ.comap f) → SameRelative θ (Set.range f)

/-- The selected singular system is acyclic on the whole boundary. In degrees
0 through 4 only absolute degree 2 can survive on an oriented filling. -/
abbrev Middle_Stmt : Prop :=
  ∃ (h : Hur) (μ : ZMod 16 ≃+ H₁ (Lens 16)), IsHurewicz h ∧ IsLensMarking 16 h μ ∧
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W], RationallyAcyclic W →
  ∀ e : Lens 16 ≃ₜ Boundary W,
    let f : C(Lens 16,W) := ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩
    let w := f (lensBasePt 16)
    ∃ (ψ : AddChar (H₁ W) ℂ) (θ : EdgeTwist W ℂ),
      Primary 2 ψ ∧ ψ ≠ 1 ∧ (∀ x, ψ (MarkedMap e μ x) = label 8 x) ∧
      firstTwisted h w ψ = 0 ∧ Monodromy h w ψ θ ∧ Low θ ∧ Low θ.inv ∧
      Contracts (θ.comap f) ∧ SameRelative θ (manifoldBoundary 4 W) ∧
      (Oriented W → ∀ j : ℕ, j = 2 ∨ j = 3 → ∀ c, θ.boundary j c = 0 →
        ∃ u, θ.boundary (j+1) u = c)

end Frontier.Portfolio07Prism
