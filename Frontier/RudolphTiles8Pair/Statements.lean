module

public import Frontier.RudolphTiles8Lift.Proofs
public import Frontier.RudolphStar8.Proofs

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
open Frontier.RudolphTiles8Lift Frontier.RudolphStar8
namespace Frontier.RudolphTiles8Pair

variable {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]


def Faces (f : C(X,Y)) (d : Tri Y) (p : ι → Tri X) :=
  (∀ i t, f (p i t) = d t) ∧
  ∀ t, regular t → ∀ x, f x = d t → ∃! i, p i t = x

abbrev Pair_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : C(X,Y)} {U : Set Y},
    (∀ y, (f ⁻¹' {y}).Finite) → IsCoveringMapOn f U →
    ∀ (d e : Tri Y), (∀ t, regular t → d t ∈ U) → (∀ t, regular t → e t ∈ U) →
    e01 e = e01 d → e12 e = e12 d → e02 e = e02 d →
    ∀ w : X ≃ₜ X, (∀ x, f (w x) = f x) →
    ∃ (ι : Type) (_ : Fintype ι) (A B u : Equiv.Perm ι) (p n : ι → Tri X),
      Faces f d p ∧ Faces f e n ∧ Both A B p n ∧ Commute A u ∧ Commute B u ∧
      (∀ i, (⟨w,w.continuous⟩ : C(X,X)).comp (p i) = p (u.symm i)) ∧
      (∀ i, (⟨w,w.continuous⟩ : C(X,X)).comp (n i) = n (u.symm i))

end Frontier.RudolphTiles8Pair
end
