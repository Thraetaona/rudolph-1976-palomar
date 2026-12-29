module

public import Frontier.RudolphDual4Transfer.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Period
open Frontier.RudolphDual4Code Canon Frontier.RudolphDual4Gauge Frontier.RudolphDual4Coordinates
  Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphFlux
  Frontier.RudolphDual4Tails Frontier.RudolphCochainCover Frontier.RudolphCochainEnds
open scoped LaurentPolynomial
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
  {p : C(X,Y)} {t : ℤ → C(X,X)} {n : ℕ}

open Frontier.RudolphDual4Transfer

/-- Only the values on finite sequences are fixed. No invariant integral
on arbitrary two-sided sequences is postulated. -/
def Sums (I : (ℤ → k) →ₗ[k] k) : Prop :=
  ∀ v : ℤ → k, (Function.support v).Finite → I v = ∑ᶠ n, v n

def period (G : Gauge p t) (I : (ℤ → k) →ₗ[k] k) (v : SingularSimplex X n → k)
    (s : SingularSimplex Y n) := I (fun i => v ((t i).comp (G.normalized s)))

def total (G : Gauge p t) (c : Coordinates) (I : (ℤ → k) →ₗ[k] k)
    (μ : TwistedChains Y ℤ 4) (v : Four X → k) :=
  Finsupp.linearCombination ℤ (period G I (fun a => v (r4 c a))) μ

abbrev Stokes_Stmt : Prop :=
  ∀ {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {p : C(X,Y)} {t : ℤ → C(X,X)} (G : Gauge p t) {c : Coordinates} {B : Set Y},
    Cyclic p t → Matches c → ∀ μ : TwistedChains Y ℤ 4,
    chainBoundary Y ℤ 3 μ ∈ twistedWithin ℤ B 3 →
    ∃ (I : (ℤ → k) →ₗ[k] k) (L : (Four X → k) →ₗ[k] k), Sums I ∧
      (∀ v, L v = total G c I μ v) ∧ ∀ v : Tet X → k, Short t v →
      RudolphDual4Cap.Relative (p ⁻¹' B) v → L (RudolphDual4Cap.differential v) = 0

abbrev Pair_Stmt : Prop :=
  ∀ {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
    {p : C(X,Y)} {t : ℤ → C(X,X)} {G : Gauge p t} {θ : EdgeTwist Y k[T;T⁻¹]}
    {c : Coordinates} {I : (ℤ → k) →ₗ[k] k},
    Cyclic p t → Matches c → Weight G θ → Sums I →
    ∀ (μ : TwistedChains Y ℤ 4) (φ : SingularSimplex Y 2 → k[T;T⁻¹]) (z : Tri X → k),
    evaluate G c z (θ.cap (show 2 + 2 = 4 from rfl) φ (mapCoeffs (Int.castRingHom _) 4 μ)) =
      total G c I μ (RudolphDual4Cap.product (decode G c φ) z)

end
end Frontier.RudolphDual4Period
