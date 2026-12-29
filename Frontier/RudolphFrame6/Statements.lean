module

public import Frontier.RudolphFailure6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphFrame6
open Frontier.RudolphCircle Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphOriented
open Frontier.RudolphCohom6Blocks Frontier.RudolphCohom6Parts Frontier.RudolphTest6
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphEichler Module
open scoped Classical
variable {X : Type} [TopologicalSpace X] {d : C₂ X} {η : LinearMap.BilinForm ℝ (H1 ℝ X)}
  {B : Blocks d η} {h m : ℕ} {C : Fin h → Curve} {v : X ≃ₜ X}

abbrev Pieces {ι : Type} (label : ι → ZerothHomotopy X) :=
  ∀ q, ({j // label j = q} → ℝ) ≃ₗ[ℝ] Coh q

def restrictTo {ι : Type} (label : ι → ZerothHomotopy X) (q : ZerothHomotopy X)
    (w : ι → ℝ) (i : {j // label j = q}) := w i.val


abbrev Assemble_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d : C₂ X} {η : LinearMap.BilinForm ℝ (H1 ℝ X)}
    (B : Blocks d η) {ι : Type} (label : ι → ZerothHomotopy X) (e : Pieces label),
    ∃ E : (ι → ℝ) ≃ₗ[ℝ] H1 ℝ X, ∀ w q, B.chart (E w) q = e q (restrictTo label q w)

def column {ι : Type} [Fintype ι] {label : ι → ZerothHomotopy X}
    (e : Pieces label) (j : ι) (q : ZerothHomotopy X) :=
  e q (restrictTo label q (Pi.basisFun ℝ ι j))

structure Frame (B : Blocks d η) (v : X ≃ₜ X) (C : Fin h → Curve) (m : ℕ) where
  label : BasisIndex C m → ZerothHomotopy X
  e : Pieces label
  fixed : ∀ a, next v (label (.inl a)) = label (.inl a)
  moved : ∀ i, next v (label (.inr i)) ≠ label (.inr i)
  J : ∀ q : ZerothHomotopy X, Module.End ℝ (Coh q)
  square : ∀ q x, J q (J q x) = -x
  positive : ∀ q x, x ≠ 0 → 0 < B.form q x (J q x)
  commute : ∀ q x, J q (pull ℝ (arrow v q) x) = pull ℝ (arrow v q) (J (next v q) x)
  pair : ∀ a q, J q (column e (.inl (a,false)) q) = column e (.inl (a,true)) q
  action : ∀ a q, pull ℝ (arrow v q) (column e (.inl (a,false)) (next v q)) =
    (eigen C a).re • column e (.inl (a,false)) q - (eigen C a).im • column e (.inl (a,true)) q

abbrev Frame_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d : C₂ X} {η : LinearMap.BilinForm ℝ (H1 ℝ X)}
    {B : Blocks d η} {h m : ℕ} {C : Fin h → Curve} {v : X ≃ₜ X},
    Frame B v C m → Nonempty (Tests C η (pull ℝ (⟨v,v.continuous⟩ : C(X,X))))

end Frontier.RudolphFrame6
end
