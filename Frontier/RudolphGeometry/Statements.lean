module

public import Frontier.RudolphOriented.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphGeometry
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual
  Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented
  Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine
open scoped Classical
noncomputable section

variable {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {X : Type} [TopologicalSpace X]

/-- Compatibility with pointwise Frobenius on actual cocycles.
No invariance of any subspace is assumed. -/
def conjugates (p : ℕ) [Fact p.Prime] (G : Diagram kn idx pos)
    (rev : Equiv.Perm (Ix G.D)) (q : H1 (GaloisField p 2) X ≃ₗ[GaloisField p 2]
      Space G.D (GaloisField p 2)) : Prop :=
  ∀ z : closed (GaloisField p 2) X, q (Submodule.Quotient.mk (RudolphScalars.power p z)) =
    rev.arrowCongr (frobeniusEquiv (GaloisField p 2) p).toEquiv (q (Submodule.Quotient.mk z))

/-- With the remaining geometric inputs the count uses the actual page
restriction and the entire geometric cup form over the selected quadratic field. -/
abbrev Count_Stmt : Prop :=
  ∀ {n m : ℕ} {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : Diagram kn idx pos) (a : Fin n → ℤ) (p : ℕ) [Fact p.Prime]
    (ζ : GaloisField p 2) (rev : Equiv.Perm (Ix G.D)), Selected G a p ζ rev →
    ∀ {X : Type} [TopologicalSpace X] {K A : Set X} {F : Motion ↥A} {Z : FiberBundleCore X X ℤ}
      {h : Z.TotalSpace → ℝ} {x : X} (le : A ⊆ K) (R : Return F Z h (AddMonoidHom.id ℤ) 1 x),
    let k := GaloisField p 2
    Total k le R →
    ∀ (c : C₂ (Slice Z A h)), boundary2 c = 0 → RudolphOriented.preserves (R.act 1) c →
    let H := fun y : ↥(Z.proj ⁻¹' K) => h y.val
    ∀ D, Filling R.lines (sub Z.proj le) H c D → Injects k (inside Z.proj K A) H D →
    let V := H1 k (Slice Z A h)
    ∃ ω : LinearMap.BilinForm k V, reads c ω ∧
    ∀ q : V ≃ₗ[k] Space G.D k, conjugates p G rev q →
      (∀ v, q (action k R 1 v) = time G.D (fun j => ζ ^ j) (q v)) →
      let f := q.toLinearMap.comp (restriction k le R.lines 0)
      let b := LinearMap.BilinForm.congr q ω
      ω.Nondegenerate → (∀ x u v, b (weight G.D x u) v = b u (weight G.D x v)) →
      let B := marked G.D (LinearMap.range f)
      (∀ i, least B (cups B b f) i → RudolphFinish.Return B (cups B b f) i p G.S) →
      B.Paired ∧ (∀ t, coefficient B t = 0) ∧ ∀ i, a i = 0

end
end Frontier.RudolphGeometry
