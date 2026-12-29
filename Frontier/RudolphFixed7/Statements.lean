module

public import Frontier.RudolphDiagonal7.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3500000
noncomputable section
open Frontier.RudolphCircle Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module
  Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphCohom6Blocks
  Frontier.RudolphCohom6Parts Frontier.RudolphLocal6
open scoped Classical
open Frontier.RudolphFrame6 Frontier.RudolphDiagonal7 Frontier.RudolphEichler
namespace Frontier.RudolphFixed7
variable {X : Type} [TopologicalSpace X] {d : C₂ X} {η : LinearMap.BilinForm ℝ (H1 ℝ X)}

def localJ (B : Blocks d η) (J : H1 ℝ X ≃ₗ[ℝ] H1 ℝ X) (q : ZerothHomotopy X) :
    End ℝ (Coh q) := (LinearMap.proj q).comp (B.chart.toLinearMap.comp
      (J.toLinearMap.comp (B.chart.symm.toLinearMap.comp (LinearMap.single ℝ (fun q => Coh q) q))))

def columns {ι : Type} {label : ι → ZerothHomotopy X}
    (q : ZerothHomotopy X) (e : ({j // label j = q} → ℝ) ≃ₗ[ℝ] Coh q) (j : ι) :=
  e (fun i => if i.val = j then 1 else 0)

/-- Only the components setwise fixed by the generator have columns to be supplied. -/
structure Fixed {h : ℕ} (C : Fin h → Curve) (B : Blocks d η) (v : X ≃ₜ X)
    (J : H1 ℝ X ≃ₗ[ℝ] H1 ℝ X) where
  label : Pair C × Bool → ZerothHomotopy X
  fixed : ∀ i, next v (label i) = label i
  e : ∀ q, next v q = q → ({j // label j = q} → ℝ) ≃ₗ[ℝ] Coh q
  pair : ∀ a q hq, localJ B J q (columns q (e q hq) (a,false)) = columns q (e q hq) (a,true)
  action : ∀ a q hq,
    pull ℝ (arrow v q) (columns (next v q) (e _ (congrArg (next v) hq)) (a,false)) =
    (eigen C a).re • columns q (e q hq) (a,false) - (eigen C a).im • columns q (e q hq) (a,true)

abbrev Complete_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d : C₂ X} {η : LinearMap.BilinForm ℝ (H1 ℝ X)}
    [FiniteDimensional ℝ (H1 ℝ X)] {B : Blocks d η} {v : X ≃ₜ X} {J : H1 ℝ X ≃ₗ[ℝ] H1 ℝ X},
    Essential d → Compatible η J (pull ℝ (⟨v,v.continuous⟩ : C(X,X))) →
    (∀ q x, J (cut B q x) = cut B q (J x)) →
    ∀ {h : ℕ} {C : Fin h → Curve}, Fixed C B v J → ∃ m, Nonempty (Frame B v C m)

end Frontier.RudolphFixed7
end
