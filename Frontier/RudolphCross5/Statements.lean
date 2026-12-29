module

public import Frontier.RudolphLocal5.Proofs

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

namespace Frontier.RudolphCross5

open Finsupp Frontier.RudolphPrism5 Frontier.RudolphLocal5

def simplex {A : Type} [TopologicalSpace A] {n : ℕ} (e : A ≃ₜ ClosedSimplex n)
    (a : C(A,X)) : SingularSimplex X n := a.comp ⟨e.symm,e.symm.continuous⟩

def encode {A : Type} [TopologicalSpace A] {n : ℕ} (e : A ≃ₜ ClosedSimplex n) :
    FreeAddCommGroup C(A,X) →+ TwistedChains X ℤ n :=
  lift fun a => single (simplex e a) 1

def sweep (c : Coordinates) (a : C₂ X) := encode c.three (prism₂ (spin X) a)

abbrev Sweep_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {c : Coordinates}, Matches c →
    ∀ a : C₂ X, boundary2 a = 0 → chainBoundary (X × Circle) ℤ 2 (sweep c a) = 0

abbrev Visible_Stmt : Prop :=
  ∀ {X k : Type} [TopologicalSpace X] [Field k] {c : Coordinates}, Matches c →
    ∀ (a : C₂ X) (w z : closed k X), cup w z a ≠ 0 →
      ¬ ∃ d, chainBoundary (X × Circle) ℤ 3 d = sweep c a

end Frontier.RudolphCross5
end
