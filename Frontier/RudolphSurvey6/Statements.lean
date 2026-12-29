module

public import Frontier.RudolphDisk6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphSurvey6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6
variable {Z : Type} [TopologicalSpace Z]

/-- Points with a shorter return than their invariant component. -/
def exceptional (w : Z ≃ₜ Z) : Set Z :=
  {x | Joined x (w x) ∧ ¬ RegularAt w x}

/-- A frame can also include components on which the action is free. -/
structure Index (w : Z ≃ₜ Z) where
  m : ℕ
  root : Fin m → Z
  fixed : ∀ i, Joined (root i) (w (root i))
  separate : ∀ i j, Joined (root i) (root j) → i = j
  full : ∀ x ∈ exceptional w, ∃ i, Joined (root i) x

structure Places (w : Z ≃ₜ Z) (x : Z) where
  n : ℕ
  nontrivial : 1 < n
  clock : Clock w x n
  count : ℕ
  two : 2 ≤ count
  point : Fin count → Z
  same : ∀ i, Joined x (point i)
  distinct : ∀ i j k, w^[k] (point i) = point j → i = j
  covers : ∀ y, Joined x y → ¬ RegularAt w y → ∃ i k, w^[k] (point i) = y

abbrev Index_Stmt : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] (w : Z ≃ₜ Z),
    (exceptional w).Finite → Nonempty (Index w)

abbrev Places_Stmt : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [T1Space Z] (w : Z ≃ₜ Z)
    {m : ℕ}, 0 < m → (∀ z, w^[m] z = z) → (exceptional w).Finite →
      ∀ x, Joined x (w x) → (∃ y, Joined x y ∧ w y ≠ y) → Nonempty (Places w x)

abbrev Separation_Stmt : Prop :=
  ∀ {Z B : Type} [TopologicalSpace Z] [T1Space Z] (γ : B → C(Circle,Z)), T1Space (Space γ)

end Frontier.RudolphSurvey6
end
