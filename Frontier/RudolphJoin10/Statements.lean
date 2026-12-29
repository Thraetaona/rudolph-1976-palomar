module

public import Frontier.RudolphAngle10A.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
open Set Filter Topology
open scoped NNReal OnePoint
open Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8
  Frontier.RudolphCaps5Glue Frontier.RudolphLabels9
open Frontier.RudolphPlaced9 (Globe)
namespace Frontier.RudolphJoin10
open Frontier.RudolphAction9 (Acts)

/-- The disjoint summands can move under the return. Their sphere maps
must agree on the particular pairs related by that return. -/
abbrev Join_Stmt : Prop :=
  ∀ {J : Type} [Finite J] [Nonempty J] {X : J → Type}
    [∀ j, TopologicalSpace (X j)] [∀ j, CompactSpace (X j)] [∀ j, T2Space (X j)]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (e : ∀ j, C(X j,Y)) (F : ∀ j, C(X j,OnePoint ℂ)) (w : Y ≃ₜ Y),
    Function.Bijective (fun p : Σ j, X j => e p.1 p.2) →
    (∀ j, Cover (F j) (Homeomorph.refl _)) →
    (∀ j x, ∃ k y, w (e j x) = e k y ∧ F k y = F j x) →
    ∃ G : C(Y,OnePoint ℂ), Cover G w ∧ ∀ j x, G (e j x) = F j x

abbrev Germ_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {e : C(X,Y)} {F : C(X,R)} {G : C(Y,R)} {j : Core → X} {k : Core → Y} {c : Mark},
    (∀ x, G (e x) = F x) → (∀ z, e (j z) = k z) → Germ F c j → Germ G c k

/-- Filled connector in the descended capped page. Its embedding preserves
the actual labels and disk parameters and is pointwise fixed. -/
abbrev Terminal_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {S A : Set Y} [CompactSpace ↥S]
    {B : Type} {m : ℕ} {l : Fin m → C(Circle,Y)} {δ : B → C(Circle,↥A)}
    {t : Fin m → B} {g : Y → Y} {u : Space δ ≃ₜ Space δ},
    0 < m → Globe S l → ∀ inc : S ⊆ A, Function.Injective t →
    (∀ j z, (δ (t j) z).val = l j z) → Acts δ g u → (∀ x ∈ S, g x = x) →
    ∃ (γ : Fin m → C(Circle,↥S)) (e : C(Space γ, Space δ)) (F : C(Space γ,R)),
      (∀ j z, (γ j z).val = l j z) ∧ Function.Injective e ∧
      (∀ x, e (base γ x) = base δ (Set.inclusion inc x)) ∧
      (∀ j z, e (disk γ j z) = disk δ (t j) z) ∧ (∀ x, u (e x) = e x) ∧
      Cover F (Homeomorph.refl _) ∧ ∀ j, Germ F .one (disk γ j)

end Frontier.RudolphJoin10
end
