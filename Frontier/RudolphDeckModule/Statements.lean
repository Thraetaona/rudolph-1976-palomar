module

public import Frontier.RudolphFieldShift.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDeckModule
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCochainEnds
  Frontier.RudolphCochainCover Frontier.RudolphCochainLaurent Frontier.RudolphFieldShift
open LaurentPolynomial
noncomputable section

variable {k J U W : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W]

def Consequence (b : Chains k J →ₗ[k] U) (p : W →ₗ[k] Chains k J)
    (E : Chains k J ≃ₗ[k] Chains k J) : Prop :=
  ∃ M : Module (L k) (Homology b p),
    let _ := M
    IsScalarTower k (L k) (Homology b p) ∧
    (∀ c : LinearMap.ker b, ∃ y : LinearMap.ker b, y.val = E c.val ∧
      T (R := k) 1 • (denom b p).mkQ c = (denom b p).mkQ y) ∧
    Function.Surjective (fun v : Homology b p => diff k • v) ∧
    (Module.Finite (L k) (Homology b p) →
      FiniteDimensional k (Homology b p) ∧
      ∃ a : L k, a ≠ 0 ∧ eval₂ (RingHom.id k) 1 a = 1 ∧ ∀ v : Homology b p, a • v = 0)

abbrev Deck_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X} (t : Path x x), Integral t →
    ∀ (deg : Travel x →+ ℤ), deg (cls t) = 1 →
    ∀ (Z : FiberBundleCore X X ℤ) (R : Regular deg Z) (k : Type) [Field k],
      Consequence (rel2 k (∅ : Set Z.TotalSpace)) (rel3 k ∅) (act k R)

end
end Frontier.RudolphDeckModule
