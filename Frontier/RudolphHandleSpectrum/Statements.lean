module

public import Frontier.RudolphHandleCups.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHandleSpectrum
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphCircle
  Frontier.RudolphOriented Frontier.RudolphGeometry Frontier.RudolphWeights
variable {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n}
  {pos : Fin m → Bool} {X : Type} [TopologicalSpace X] {h : C(X,X)}
  {G : Diagram kn idx pos} {a : Fin n → ℤ} {ζ : GaloisField p 2}
  {rev : Equiv.Perm (Ix G.D)} {P : Handles G.D X}

/-- Equality on the measured cohomology coordinates using the supplied
page, actual pullback and one ordinary graph-edge cochain at each node. -/
abbrev Identify_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n}
    {pos : Fin m → Bool} {X : Type} [TopologicalSpace X] {h : C(X,X)}
    {G : Diagram kn idx pos} {a : Fin n → ℤ} {ζ : GaloisField p 2}
    {rev : Equiv.Perm (Ix G.D)} {P : Handles G.D X},
    Selected G a p ζ rev →
    let k := GaloisField p 2
    ∀ (T : Tests P h k) {c : C₂ X}, Evaluates P c →
      ∃ q : H1 k X ≃ₗ[k] Space G.D k, conjugates p G rev q ∧
        (∀ v, q (pull k h v) = time G.D (fun j => ζ ^ j) (q v)) ∧
        (∀ z, q (Submodule.Quotient.mk z) = transform T ζ z) ∧
        ∀ ω : LinearMap.BilinForm k (H1 k X), reads c ω →
          let b := LinearMap.BilinForm.congr q ω
          ω.Nondegenerate ∧ (∀ x u v, b (weight G.D x u) v = b u (weight G.D x v)) ∧
          ∀ x u v, b (q u) (weight G.D x (q v)) =
            ∑ i, x (P.node i) * formAt P.g (P.rows k u) (P.rows k v) i

abbrev OrbitFrob_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n}
    {pos : Fin m → Bool} {X : Type} [TopologicalSpace X] {h : C(X,X)}
    {G : Diagram kn idx pos} {ζ : GaloisField p 2} {rev : Equiv.Perm (Ix G.D)}
    {P : Handles G.D X},
    (∀ a, (rev a).1 = a.1) →
    (∀ a, frobeniusEquiv (GaloisField p 2) p (ζ ^ a.2.val) = ζ ^ (rev a).2.val) →
    ∀ (T : Tests P h (GaloisField p 2)) (z : closed (GaloisField p 2) X),
      transform T ζ (RudolphScalars.power p z) =
        rev.arrowCongr (frobeniusEquiv (GaloisField p 2) p).toEquiv (transform T ζ z)

end
end Frontier.RudolphHandleSpectrum
