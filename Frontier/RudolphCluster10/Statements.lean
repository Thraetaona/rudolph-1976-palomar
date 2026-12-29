module

public import Frontier.RudolphJoin10.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
  Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8 Frontier.RudolphLabels9
open scoped Classical OnePoint
open Frontier.RudolphJoin10
namespace Frontier.RudolphCluster10

variable {Y : Type} [TopologicalSpace Y] {B : Type} {δ : B → C(Circle,Y)}

structure Part (δ : B → C(Circle,Y)) where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [t2 : T2Space X]
  e : C(X,Space δ)
  F : C(X,R)
  inj : Function.Injective e
  cov : Cover F (Homeomorph.refl _)
  rim : ∀ b z, disk δ b z ∈ range e → base δ (δ b 1) ∈ range e

attribute [instance] Part.top Part.compact Part.t2

def Has (P : Part δ) (b : B) :=
  ∃ (j : Core → P.X) (c : Mark), (∀ z, P.e (j z) = disk δ b z) ∧ Germ P.F c j

def Over (P : Part δ) (x : Y) := base δ x ∈ range P.e

def Moves {I : Type} (P : I → Part δ) (w : Space δ ≃ₜ Space δ) :=
  ∀ i x, ∃ j y, w ((P i).e x) = (P j).e y ∧ (P j).F y = (P i).F x

abbrev Cluster_Stmt : Prop :=
  ∀ {Y B I : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Finite B]
    [Finite I] [Nonempty I] {δ : B → C(Circle,Y)} (P : I → Part δ)
    (w : Space δ ≃ₜ Space δ),
    (∀ x, ∃! i, Over (P i) x) → (∀ b, ∃ i, Has (P i) b) → Moves P w →
      ∃ F : C(Space δ,R), Cover F w ∧ ∀ b, ∃ c, Germ F c (disk δ b)

end Frontier.RudolphCluster10
end
