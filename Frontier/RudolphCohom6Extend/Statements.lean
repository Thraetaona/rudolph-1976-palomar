module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Extend

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]

def Local (U : Set X) (z : Edge X → ℝ) : Prop :=
  ∀ a : Tri ↥U, z ((inc U).comp (e01 a)) + z ((inc U).comp (e12 a)) = z ((inc U).comp (e02 a))

abbrev Extend_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {U V : Set X}, IsOpen U → IsOpen V → U ∪ V = univ →
    ∀ z : Edge X → ℝ, Local U z → Local V z →
      ∃! w : closed ℝ X, (∀ e : Edge ↥U, w.val ((inc U).comp e) = z ((inc U).comp e)) ∧
        (∀ e : Edge ↥V, w.val ((inc V).comp e) = z ((inc V).comp e))

abbrev Local_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {U V : Set X}, IsOpen U → IsOpen V → U ∪ V = univ →
    ∀ (z : closed ℝ X) (g : X → ℝ),
      (∀ e : Edge ↥U, z.val ((inc U).comp e) = g (inc U (e 1)) - g (inc U (e 0))) →
      (∀ e : Edge ↥V, z.val ((inc V).comp e) = g (inc V (e 1)) - g (inc V (e 0))) →
      ∀ e : Edge X, z.val e = g (e 1) - g (e 0)

end Frontier.RudolphCohom6Extend
end
