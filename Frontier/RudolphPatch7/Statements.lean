module

public import Frontier.RudolphBand7.Proofs
public import Frontier.RudolphHaus7.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
open Canon Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict Frontier.RudolphCohom6Collar
  Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Cup
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphCaps5Open
variable {X Y S B D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
namespace Frontier.RudolphPatch7

open Frontier.RudolphBand7

def polarPoint (z : Circle) (t : I) : Disc :=
  ⟨(1 - (t:ℝ)/2) • (z:ℂ),by
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith [t.2.2])]
    linarith [t.2.1]⟩

structure Patch (A : Set Y) (γ : B → C(Circle,↥A)) where
  U : Set Y
  opened : IsOpen U
  sub : A ⊆ U
  f : C(↥U,Space γ)
  emb : IsOpenEmbedding f
  fixed : ∀ x : A, f ⟨x.val,sub x.property⟩ = base γ x
  enters : ∀ x : U, x.val ∉ A → f x ∈ inside γ
  covers : ∀ b : B, ∃ z : Core, disk γ b z ∈ range f

abbrev Patch_Stmt : Prop :=
  ∀ {Y B : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {A : Set Y} {γ : B → C(Circle,↥A)}, IsClosed A → Strip A γ → Nonempty (Patch A γ)

end Frontier.RudolphPatch7
end
