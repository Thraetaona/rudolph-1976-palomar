module

public import Frontier.Neon07LensCobordism.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
namespace Frontier.Portfolio07Top

open Frontier.Review07LensCobordism Frontier.Neon07LensCobordism
open scoped Manifold

/-- For the actual boundary inclusion of a compact TOP rational ball, a
vanishing map on H₁ forces the entire first homology of the boundary to vanish.
No orientation, collar, linking form or triangulation is supplied. -/
abbrev BoundaryImage_Stmt : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W] [PathConnectedSpace (Boundary W)],
    RationallyAcyclic W →
    induced (⟨Subtype.val, continuous_subtype_val⟩ : C(Boundary W, W)) = 0 →
    Subsingleton (H₁ (Boundary W))

/-- The geometrically marked generator must survive with some order > 1. -/
abbrev LensGenerator_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n], 1 < n → ∀ (μ : ZMod n ≃+ H₁ (Lens n))
    (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W],
    RationallyAcyclic W → ∀ e : Lens n ≃ₜ Boundary W, MarkedMap e μ 1 ≠ 0

/-- Near-central labels for every nonzero image of the cyclic boundary.
This is independent of a duality identification of the kernel. -/
abbrev CentralCharacter_Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n] (i : ZMod n →+ G),
    i 1 ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ addOrderOf (i 1) →
    let a : ZMod n := ↑((n / p) * (p / 2))
    a ≠ 0 ∧ Primary p (label a) ∧ (∀ x, i x = 0 → label a x = 1) ∧
    (|defect n 1 a.val| = 1 → n = 4)

/-- A selected primary character on the actual filling is nontrivial on
the boundary and has zero twisted first Betti number. -/
abbrev SelectedExtension_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n], 1 < n →
    ∀ (h : Hur) (μ : ZMod n ≃+ H₁ (Lens n)), IsHurewicz h → IsLensMarking n h μ →
    ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W] (w : W), RationallyAcyclic W →
    ∀ (e : Lens n ≃ₜ Boundary W) (p : ℕ), p.Prime → p ∣ addOrderOf (MarkedMap e μ 1) →
      let a : ZMod n := ↑((n / p) * (p / 2))
      a ≠ 0 ∧ (|defect n 1 a.val| = 1 → n = 4) ∧
        ∃ ψ : AddChar (H₁ W) ℂ, Primary p ψ ∧ ψ ≠ 1 ∧
          (∀ x, ψ (MarkedMap e μ x) = label a x) ∧ firstTwisted h w ψ = 0

/-- A geometric counterexample to the full signature input would follow
from an actual filling of L(16,1). The character and the failure at label 8
are conclusions, with no duality or signature hypothesis. -/
abbrev SixteenWitness_Stmt : Prop :=
  ∃ (h : Hur) (μ : ZMod 16 ≃+ H₁ (Lens 16)), IsHurewicz h ∧ IsLensMarking 16 h μ ∧
    Lag (multiples 16 4) ∧ defect 16 1 8 = 7 ∧
    ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [T2Space W] [CompactSpace W] [ConnectedSpace W] (w : W), RationallyAcyclic W →
      ∀ e : Lens 16 ≃ₜ Boundary W, ∃ ψ : AddChar (H₁ W) ℂ, Primary 2 ψ ∧ ψ ≠ 1 ∧
        (∀ x, ψ (MarkedMap e μ x) = label 8 x) ∧ firstTwisted h w ψ = 0 ∧
        ¬ SignatureData (firstTwisted h w ψ) 0 (defect 16 1 8)

/-- Removing the half-order assumption for all n. The signature theorem
is the only outstanding geometric input here. -/
abbrev SignatureOnly_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n], ∃ (h : Hur) (μ : ZMod n ≃+ H₁ (Lens n)),
    IsHurewicz h ∧ IsLensMarking n h μ ∧
    (SignatureInput μ h → Bounds n → n = 1 ∨ n = 4)

end Frontier.Portfolio07Top
