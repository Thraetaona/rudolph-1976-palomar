module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs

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
namespace Frontier.RudolphBand7

def bandRadius (r : Radial) (t : I) : Radial :=
  ⟨if r = RudolphBookCyclic.inner then 1/4 + (t:ℝ)/16 else 1/2 - (t:ℝ)/16,
    by split <;> constructor <;> linarith [t.property.1,t.property.2]⟩

/-- A strip on the removed side of the seams. Its open end leaves room for the opposite strip. -/
structure Strip [TopologicalSpace D] (A : Set Y) (γ : D → C(Circle,↥A)) where
  e : C((D × Circle) × I,Y)
  start : ∀ b z, e ((b,z),0) = (γ b z).val
  enters : ∀ u t, e (u,t) ∈ A ↔ t = 0
  inj : Function.Injective e
  opened : IsOpen (A ∪ e '' {x | x.2 ≠ 1})

abbrev Lift_Stmt : Prop :=
  ∀ {X Y B D : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace D] [DiscreteTopology D]
    {A : Set X} (e : C(B × Radial,X)), Function.Injective e → A = remainder e →
    ∀ (i : C(Y,X)), IsCoveringMap i →
    ∀ (γ : D → C(Circle,↥(i ⁻¹' A))), Function.Injective (fun p : D × Circle => γ p.1 p.2) →
    (∀ x : ↥(i ⁻¹' A), i x.val ∈ range e ↔ ∃ b z, x = γ b z) →
      Nonempty (Strip (i ⁻¹' A) γ)

end Frontier.RudolphBand7
end
