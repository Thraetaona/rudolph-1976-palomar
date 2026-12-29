module

public import Frontier.RudolphDual4Code.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Transfer
open Frontier.RudolphDual4Code Canon Frontier.RudolphDual4Gauge Frontier.RudolphDual4Coordinates
  Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphFlux
  Frontier.RudolphDual4Tails Frontier.RudolphCochainCover Frontier.RudolphCochainEnds
open scoped LaurentPolynomial
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
  {p : C(X,Y)} {t : ℤ → C(X,X)} {n : ℕ}

open Frontier.RudolphActualPair

def evaluate (G : Gauge p t) (c : Coordinates) (z : Tri X → k) :
    TwistedChains Y k[T;T⁻¹] 2 →ₗ[k] k :=
  Finsupp.lsum k fun a => (Finsupp.linearCombination k
    (fun i => z (r2 c ((t i).comp (G.normalized a))))).comp
       (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

abbrev Transfer_Stmt : Prop :=
  ∀ {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {p : C(X,Y)} {t : ℤ → C(X,X)} {G : Gauge p t} {θ : EdgeTwist Y k[T;T⁻¹]} {c : Coordinates},
    Cyclic p t → Matches c → Weight G θ → ∀ (B : Set Y) (x), rel2 k (p ⁻¹' B) x = 0 →
    ∃ y : TwistedChains Y k[T;T⁻¹] 2, θ.boundary 1 y ∈ twistedWithin k[T;T⁻¹] B 1 ∧
    ∀ z : co k (p ⁻¹' B) Δ2, cob k (p ⁻¹' B) z = 0 →
      let f := evaluate G c (fun a => z (gen k (p ⁻¹' B) a))
      f y = z x ∧ (∀ v, f (θ.boundary 2 v) = 0) ∧ ∀ b ∈ twistedWithin k[T;T⁻¹] B 2, f b = 0

end
end Frontier.RudolphDual4Transfer
