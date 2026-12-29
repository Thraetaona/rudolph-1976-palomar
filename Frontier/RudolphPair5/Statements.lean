module

public import Frontier.RudolphCross5.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphPair5

open Finsupp Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5

abbrev Pair_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {c : Coordinates},
    Matches c → Thick X → ∀ y : C₃ X, boundary3 y = 0 →
    (∀ x, IsLocalGenerator ∅ x (mapCoeffs (Int.castRingHom ℝ) 3 (encode c.three y))) →
    ∀ (z : closed ℝ X),
      (∀ b, (∀ d, delta b d = 0) → lift (back b z.val) y = 0) → z ∈ exacts ℝ X

abbrev Page_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {c : Coordinates},
    Matches c → Thick (X × Circle) → ∀ a : C₂ X, boundary2 a = 0 →
    (∀ x, ¬ IsRelNull ∅ {x} (sweep c a)) →
    ∀ b : LinearMap.BilinForm ℝ (H1 ℝ X), reads a b → b.Nondegenerate

end Frontier.RudolphPair5
end
