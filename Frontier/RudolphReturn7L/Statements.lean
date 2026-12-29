module

public import Frontier.RudolphReturn7K.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7L
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology Filter
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6

open Frontier.RudolphSplit6 Frontier.RudolphList6 Frontier.RudolphReturn7J

variable {Z : Type} [TopologicalSpace Z]

def TurnsAt (w : Z ≃ₜ Z) (x : Z) (q : Circle) :=
  ∃ (u : Z → ℂ) (S : Set Z), ContinuousAt u x ∧ u x = 0 ∧ S ∈ 𝓝 x ∧ InjOn u S ∧
    ∀ᶠ y in 𝓝 x, u (w^[minimalPeriod w x] y) = (q:ℂ) * u y

abbrev Dense_Stmt : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [T1Space Z] {w : Z ≃ₜ Z} {x : Z},
    (exceptional w).Finite → x ∈ exceptional w →
    ∃ᶠ y in 𝓝 x, Joined x y ∧ RegularAt w y

abbrev Primitive_Stmt : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [T1Space Z] {w : Z ≃ₜ Z} {x : Z} {N e : ℕ} {q : Circle},
    (exceptional w).Finite → x ∈ exceptional w → TurnsAt w x q →
    0 < N → Clock w x N → minimalPeriod w x * e = N →
    IsPrimitiveRoot (q:ℂ) e

end Frontier.RudolphReturn7L
end
