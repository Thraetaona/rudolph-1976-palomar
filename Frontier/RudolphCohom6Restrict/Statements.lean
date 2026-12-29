module

public import Frontier.RudolphCohom6Radial.Proofs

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
namespace Frontier.RudolphCohom6Restrict

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Frontier.RudolphCohom6Radial

open Frontier.RudolphCohom6Radial

abbrev Mono_Stmt : Prop :=
  ∀ {S B : Type} [TopologicalSpace S] (γ : B → C(Circle,S)),
    Function.Injective (pull ℝ (attach γ))

abbrev Image_Stmt : Prop :=
  ∀ {S B : Type} [TopologicalSpace S] (γ : B → C(Circle,S)) (x : H1 ℝ S),
    x ∈ LinearMap.range (pull ℝ (attach γ)) ↔ ∀ b, pull ℝ (γ b) x = 0

end Frontier.RudolphCohom6Restrict
end
