module

public import Frontier.RudolphCohom6Support.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Locus

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5

def tube (i : C(S,X)) : C(S × Circle,X × Circle) :=
  ⟨fun x => (i x.1,x.2),by fun_prop⟩

abbrev Slant_Stmt : Prop :=
  ∀ {X S : Type} [TopologicalSpace X] [TopologicalSpace S] {c : Coordinates},
    Matches c → ∀ (i : C(S,X)) (φ : SingularSimplex (X × Circle) 2 → ℝ),
    (∃ g, (EdgeTwist.trivial (S × Circle) ℝ).coboundary 1 g = fun a => φ ((tube i).comp a)) →
    ∀ w : closed ℝ X, w.val = RudolphPrism5.slab (fun d => φ (simplex c.two d)) →
      pre ℝ i w ∈ exacts ℝ S

abbrev Locus_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {c : Coordinates},
    Matches c → Thick (X × Circle) → ∀ a : C₂ X, boundary2 a = 0 →
    (∀ x, ¬ IsRelNull ∅ {x} (sweep c a)) → ∀ b : LinearMap.BilinForm ℝ (H1 ℝ X),
    reads a b → ∀ A : Set X, IsCompact A → b.orthogonal (vanishing A) ≤ vanishing Aᶜ

end Frontier.RudolphCohom6Locus
end
