module

public import Frontier.RudolphCarry7.Proofs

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
namespace Frontier.RudolphAcross7

/-- Equality of the integral local classes via two open embeddings.
The same relative chain represents both classes with their signs. -/
def Common {U : Set X} (f : C(↥U,S)) (y : C₂ X) (d : C₂ S) (x : ↥U) :=
  ∀ (c : Coordinates), Matches c → ∀ z : Circle,
    ∃ a : TwistedChains (↥U × Circle) ℤ 3, IsRelCycle ∅ {(x,z)} a ∧
      ¬ IsRelNull ∅ {(x,z)} a ∧
      IsRelNull ∅ {(x.val,z)} (sweep c y - pushTwisted ℤ (RudolphDeck5.extend (inc U)) 3 a) ∧
      IsRelNull ∅ {(f x,z)} (sweep c d - pushTwisted ℤ (RudolphDeck5.extend f) 3 a)

abbrev Across_Stmt : Prop :=
  ∀ {X S D : Type} [TopologicalSpace X] [TopologicalSpace S] [T1Space S] [TopologicalSpace D]
    {U V : Set X} {f : C(↥U,S)} {F : C(D,S)}, IsOpenEmbedding f →
    ∀ {u : C₂ ↥U} {v : C₂ ↥V} {w : C₂ D} {y : C₂ X} {d : C₂ S},
    Essential y →
    (∃ b : C₃ X, boundary3 b = push₂ (inc U) u + push₂ (inc V) v - y) →
    d = push₂ f u - push₂ F w → boundary2 d = 0 →
    ∀ x : ↥U, x.val ∉ V → f x ∉ range F →
      Common f y d x ∧ ∀ c : Coordinates, Matches c → ∀ z : Circle,
        ¬ IsRelNull ∅ {(f x,z)} (sweep c d)

end Frontier.RudolphAcross7
end
