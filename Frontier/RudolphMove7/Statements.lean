module

public import Frontier.RudolphComponent7.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
open Canon Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict Frontier.RudolphCohom6Collar
  Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Cup
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphCaps5Open
variable {X Y S B D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
namespace Frontier.RudolphMove7

open Frontier.RudolphAcross7 Frontier.RudolphPatch7 Frontier.RudolphRetain7
open Frontier.RudolphCohom6Blocks

def LocalEq (y z : C₂ X) (x : X) : Prop :=
  ∀ c : Coordinates, Matches c → ∀ t : Circle,
    IsRelNull ∅ {(x,t)} (sweep c y - sweep c z)

abbrev Match_Stmt : Prop :=
  ∀ {X S : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace S]
    {U : Set X}, IsOpen U → ∀ {f : C(↥U,S)}, IsOpenEmbedding f →
    ∀ {y : C₂ X} {d : C₂ S} {x : ↥U}, boundary2 y = 0 → Common f y d x →
    ∀ {W : Type} [TopologicalSpace W] (i : C(W,↥U)) (a : C₂ W),
      LocalEq y (push₂ ((inc U).comp i) a) x.val → LocalEq d (push₂ (f.comp i) a) (f x)

abbrev Invariant_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Finite B] {A : Set X}
    {γ : B → C(Circle,↥A)} (_ : Collar A γ) (J : Patch A γ)
    {d : C₂ (Space γ)} {b : LinearMap.BilinForm ℝ (H1 ℝ (Space γ))} (_ : Blocks d b)
    {y : C₂ X}, boundary2 y = 0 → boundary2 d = 0 → Retained J y d →
    ∀ (v : X ≃ₜ X) (w : Space γ ≃ₜ Space γ), RudolphOriented.preserves v y →
    (∀ a : A, ∃ z : A, w (base γ a) = base γ z ∧ z.val = v a.val) →
    ∀ c : Coordinates, Matches c →
      ∃ b, chainBoundary (Space γ × Circle) ℤ 3 b =
        sweep c (push₂ ⟨w,w.continuous⟩ d) - sweep c d

end Frontier.RudolphMove7
end
