module

public import Frontier.RudolphCompact.Statements
public import Frontier.RudolphSmall.Proofs
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphStraighten
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphCompact
open scoped unitInterval
noncomputable section

variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y]

/-- The smallness test is entirely downstairs, after compression. -/
def Tiny (b : C(Y,X)) (δ : ℝ) (a : Tri Y) : Prop :=
  ∀ s t, dist (b (a s)) (b (a t)) < δ

/-- A simultaneous choice on shared edges. Triangle homotopies need only
exist on small simplices. No covering transformation or lift is chosen
in the statement of the result. -/
def Straightens (p : C(Y,X)) (S : Set (Tri X)) : Prop :=
  ∃ (Q : C(Y,Y)) (δ : ℝ) (J : Edge Y → C(unitInterval × unitInterval,Y)),
    (ContinuousMap.id Y).Homotopic Q ∧ 0 < δ ∧
    ∀ a, Tiny (p.comp Q) δ a → ∃ H : C(unitInterval × Δ2,Y),
      (∀ z, H (0,z) = Q (a z)) ∧
      p.comp (⟨fun z => H (1,z), by fun_prop⟩ : Tri Y) ∈ S ∧
      (∀ t z, H (t,⟨(z,0),bot_le⟩) = J (e01 a) (t,z)) ∧
      (∀ t z, H (t,⟨(1,z),le_top⟩) = J (e12 a) (t,z)) ∧
      (∀ t z, H (t,⟨(z,z),le_rfl⟩) = J (e02 a) (t,z))

/-- One finite list of base simplices suffices simultaneously for
every covering of the raw disk complement. -/
abbrev Straighten_Stmt : Prop :=
  ∀ {k d : Loop}, Disk k d → Compress ↥(complement d) →
    ∃ S : Set (Tri ↥(complement d)), S.Finite ∧
      ∀ (Y : Type) [TopologicalSpace Y] (p : C(Y,↥(complement d))),
        IsCoveringMap p → Straightens p S

end
end Frontier.RudolphStraighten
