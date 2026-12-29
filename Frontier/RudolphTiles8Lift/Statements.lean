module

public import Frontier.RudolphTiles8.Proofs
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
open scoped Classical

open Frontier.RudolphSingular
open scoped unitInterval
namespace Frontier.RudolphTiles8Lift

def regular (t : Δ2) := 0 < (t.val.1:ℝ) ∧ (t.val.2:ℝ) < 1 ∧
  (t.val.1:ℝ) < (t.val.2:ℝ) + 1

abbrev Convex_Stmt : Prop :=
  ∀ {X Y E : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : C(X,Y)} {U : Set Y}, (∀ y, (f ⁻¹' {y}).Finite) → IsCoveringMapOn f U →
    ∀ {s t : Set E}, Convex ℝ s → ∀ (h : s ⊆ t), t ⊆ closure s →
    ∀ (d : C(↥t,Y)), (∀ a : ↥s, d (inclusion h a) ∈ U) →
    ∀ (a : ↥s) (x : X), f x = d (inclusion h a) →
    ∃! g : C(↥t,X), g (inclusion h a) = x ∧ ∀ b, f (g b) = d b

abbrev Triangle_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : C(X,Y)} {U : Set Y},
    (∀ y, (f ⁻¹' {y}).Finite) → IsCoveringMapOn f U →
    ∀ (d : Tri Y), (∀ t, regular t → d t ∈ U) →
    ∀ a, regular a → ∀ x, f x = d a →
    ∃! g : Tri X, g a = x ∧ ∀ b, f (g b) = d b

abbrev Edge_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : C(X,Y)} {U : Set Y},
    (∀ y, (f ⁻¹' {y}).Finite) → IsCoveringMapOn f U →
    ∀ (d : Edge Y), (∀ t : I, 0 < (t:ℝ) → (t:ℝ) < 1 → d t ∈ U) →
    ∀ (a : I), 0 < (a:ℝ) → (a:ℝ) < 1 → ∀ x, f x = d a →
    ∃! g : Edge X, g a = x ∧ ∀ b, f (g b) = d b

end Frontier.RudolphTiles8Lift
end
