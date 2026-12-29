module

public import Frontier.RudolphCohom6Disks.Proofs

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
namespace Frontier.RudolphCohom6Chain

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5
open Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Locus Frontier.RudolphCohom6Restrict
open Frontier.RudolphReduce5 Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Moves
  Frontier.RudolphTowers Frontier.RudolphPlaces Frontier.RudolphYLine Frontier.RudolphRimAction
  Frontier.RudolphZSurface
open Frontier.RudolphCohom6Collar
open Frontier.RudolphCohom6Disks

def CutCycle (U V : Set X) (f : C(↥U,S)) {D : Type} [TopologicalSpace D] (F : C(D,S))
    (c : C₂ X) (d : C₂ S) : Prop :=
  ∃ (u : C₂ ↥U) (v : C₂ ↥V) (w : C₂ D), d = push₂ f u - push₂ F w ∧
    boundary2 (push₂ (inc U) u + push₂ (inc V) v) = 0 ∧
    (∀ z y : closed ℝ X, cup z y (push₂ (inc U) u + push₂ (inc V) v) = cup z y c) ∧
    push₁ f (boundary2 u) = push₁ F (boundary2 w)

abbrev Split_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = univ →
    ∀ c : C₂ X, boundary2 c = 0 →
      ∃ (u : C₂ ↥U) (v : C₂ ↥V), boundary2 (push₂ (inc U) u + push₂ (inc V) v) = 0 ∧
        ∀ z y : closed ℝ X, cup z y (push₂ (inc U) u + push₂ (inc V) v) = cup z y c

abbrev Close_Stmt : Prop :=
  ∀ {X S D : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace D]
    (U V : Set X), IsOpen U → IsOpen V → U ∪ V = univ →
    ∀ (f : C(↥U,S)) (F : C(D,S)), Function.Injective F →
    (∀ e : Edge ↥U, (∀ t, inc U (e t) ∈ V) → ∃ d : Edge D, F.comp d = f.comp e) →
    (∀ c : C₁ D, boundary1 c = 0 → ∃ d : C₂ D, boundary2 d = c) →
    ∀ c : C₂ X, boundary2 c = 0 →
      ∃ d : C₂ S, boundary2 d = 0 ∧ CutCycle U V f F c d

end Frontier.RudolphCohom6Chain
end
