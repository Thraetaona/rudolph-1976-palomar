module

public import Frontier.RudolphTiles8Sphere.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
open scoped Classical

open Frontier.RudolphSingular
open scoped unitInterval
open Frontier.RudolphCaps5Glue
namespace Frontier.RudolphTiles8Glue

abbrev Cap_Stmt : Prop :=
  ∀ {S B Y : Type} [TopologicalSpace S] [TopologicalSpace Y] [Finite B]
    {γ : B → C(Circle,S)} (w : Space γ ≃ₜ Space γ)
    (h : C(S,Y)) (k : B → C(Disc,Y)),
    (∀ y, (h ⁻¹' {y}).Finite) → (∀ b y, (k b ⁻¹' {y}).Finite) →
    (∀ b z, k b (edge z) = h (γ b z)) →
    (∀ a, ∃ c, w (base γ a) = base γ c ∧ h c = h a) →
    (∀ b z, ∃ c t, w (disk γ b z) = disk γ c t ∧ k c (includeCore t) = k b (includeCore z)) →
    ∃ f : C(Space γ,Y), (∀ a, f (base γ a) = h a) ∧ (∀ b z, f (fill γ b z) = k b z) ∧
      (∀ y, (f ⁻¹' {y}).Finite) ∧ (∀ x, f (w x) = f x)

abbrev Patch_Stmt : Prop :=
  ∀ {X Y ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [Finite ι] (f : C(X,Y)) (U : Set Y)
    (P : ι → Set Y), (∀ i, IsClosed (P i)) → (∀ y, ∃ i, y ∈ P i) →
    (∀ i, IsOpenMap ((P i).restrictPreimage f)) →
    (∀ i, IsCoveringMapOn ((P i).restrictPreimage f) (Subtype.val ⁻¹' U)) →
    IsOpenMap f ∧ IsCoveringMapOn f U

end Frontier.RudolphTiles8Glue
end
