module

public import Frontier.RudolphPair5.Proofs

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

namespace Frontier.RudolphDeck5

open Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLiftSum

def extend (p : C(Y,X)) : C(Y × Circle,X × Circle) :=
  ⟨fun a => (p a.1,a.2),by fun_prop⟩

abbrev Norm_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Finite G]
    {p : C(Y,X)} {T : G → C(Y,Y)}, Principal p T →
    ∀ L : Lifts p T, ∀ a : C₂ X,
      push₂ p (L.tri a) = Nat.card G • a ∧ ∀ g, push₂ (T g) (L.tri a) = L.tri a

abbrev Whole_Stmt : Prop :=
  ∀ {X Y G k : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CompactSpace X] [CompactSpace Y] [PathConnectedSpace X] [AddGroup G] [Finite G] [Field k]
    {p : C(Y,X)} {T : G → C(Y,Y)}, Principal p T →
    Thick (X × Circle) → Thick (Y × Circle) →
    ∀ (L : Lifts p T) (a : C₂ X), boundary2 a = 0 →
    ∀ (w z : closed k X), cup w z a ≠ 0 →
    ∀ b : LinearMap.BilinForm ℝ (H1 ℝ Y), reads (L.tri a) b → b.Nondegenerate

end Frontier.RudolphDeck5
end
