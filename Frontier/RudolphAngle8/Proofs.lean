module

public import Frontier.RudolphAngle8.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphAngle8



variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphTowers Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic
  Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphPhase Frontier.RudolphCaps5Actual Frontier.RudolphFlight

variable {A : Set X} {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {D : Forest n} {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphSense8B Frontier.RudolphSense8E Frontier.RudolphActual7
open Frontier.RudolphCohom6Disks


open Frontier.RudolphSense8F Frontier.RudolphBridge8 Frontier.RudolphMesh8
theorem geometry : Geometry_Stmt := by
  intro X _ A F Z h x n D R V node Y G B _ _ _ _ _ _ _ p T pr th L a ca es U γ bd C J d ω M
    cd rt α θ w no _ _ f cov
  obtain ⟨ι,fi,A',B',u,pos,neg,mos⟩ := RudolphBridge8.bridge cov
  have cyc := RudolphBridge8.boundary mos.2.1
  refine ⟨ι,fi,A',B',u,pos,neg,mos,cyc,?_⟩
  intro z l v cz edge top labels
  apply no
  have eq := RudolphSense8F.cuts V node pr th L a ca es bd C J M cd rt z l v cz edge _ cyc top
  exact ⟨ι,fi,A',B',u,pos,neg,⟨mos.1,mos.2.1,mos.2.2.1,mos.2.2.2.1,mos.2.2.2.2.1,eq⟩,labels⟩

end Frontier.RudolphAngle8
end
