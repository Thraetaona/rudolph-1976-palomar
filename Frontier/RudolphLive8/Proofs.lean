module

public import Frontier.RudolphLive8.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphLive8



open Frontier.RudolphSpace Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphHeight
  Frontier.RudolphPhase Frontier.RudolphTowers Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphTower Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphLift
  Frontier.RudolphTransport Frontier.RudolphSeamOrbit Frontier.RudolphHandleCups
  Frontier.RudolphPageDual Frontier.RudolphZSurface Frontier.RudolphLagFinish

open Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphDeck5


open Frontier.RudolphLocal6 Frontier.RudolphZSurface Frontier.RudolphCaps5Mount
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphCaps5Actual
  Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphRings
  Frontier.RudolphCaps5Select Frontier.RudolphCohom6Blocks Frontier.RudolphRetain7
  Frontier.RudolphPatch7 Frontier.RudolphSense8F Frontier.RudolphSense8E
  Frontier.RudolphMesh8 Frontier.RudolphBridge8 Frontier.RudolphModel5
  Frontier.RudolphRecord8 Frontier.RudolphCohom6Collar
open Frontier.RudolphSmoothSigned Frontier.RudolphBookGlue Frontier.RudolphCaps5Arcs
  Frontier.RudolphPlaces Frontier.RudolphHelix Frontier.RudolphCohom6Disks
theorem prep : Prep_Stmt := by
  intro d e rad a tube ha lt path x deg t Z h φ F based m reg good E V _ _ R₀ U α B H _ _ f Y D R i fin
    above moves
  let _ := fin
  let _ : Finite (E × V) := Finite.of_equiv _ H.e
  let _ : Finite E := Finite.of_injective (fun a => (a,(0 : V))) (fun _ _ e => congrArg Prod.fst e)
  let _ : Finite V := Finite.of_injective (fun c => ((0 : E),c)) (fun _ _ e => congrArg Prod.snd e)
  have cov : IsCoveringMap i := by
    have eq : ⇑i = (level Z.proj (full d e a) h).restrictPreimage f :=
      funext fun b => Subtype.ext (above b)
    rw [eq]
    exact H.further.restrictPreimage _
  have pr := RudolphTogether.sheets H.reg
    (fun q => ⟨((H.sheets q).symm (0,0)).val,((H.sheets q).symm (0,0)).property⟩)
    D R i cov above moves
  obtain ⟨t₂, cp, thick⟩ := RudolphThick5.slice tube ha lt reg good D
  obtain ⟨t₂', cp', thick'⟩ :=
    RudolphThick5.slice tube ha lt H.reg (RudolphHeight.pullback m good H) R
  let _ := RudolphThick5.connected path based reg m.one D
  exact ⟨inferInstance,t₂',cp',thick',pr⟩

theorem live : Live_Stmt := by
  intro X Y _ _ _ _ _ n m K idx pos A D Z h x G R J V stable _ E Q _ _ p s r hp _ T k M _ _ _
    f l W i v P G₀ _ _ T₀ pr th L a ca es rims U data
  obtain ⟨D',C,b,_,_,_,_,_,ω,t,e,d₀,_,_,_,_,_,_,_,_,_,_,_,_,_,
    J',d,B,hd,ret,read,_,_,_,_,zero,no,_⟩ := data
  have band := (RudolphActual7.actual stable pr.cover D').2
  let _ := D'.finite
  let _ := Fintype.ofFinite (Keys i rims)
  let _ := J.symm.t2Space
  have cl : IsClosed U := stable.2.2.1.isClosed.preimage i.continuous
  let _ : CompactSpace ↥U := isCompact_iff_compactSpace.mp cl.isCompact
  let _ : T2Space (Space D'.γ) := (RudolphHaus7.haus D'.γ).2
  let _ : CompactSpace (Space D'.γ) := (glued D'.γ).2.2.2
  have node : ∃ j, 0 < G.D.copies j := by
    exact ⟨l,(G.label.numeric G.D.block).level l⟩
  refine ⟨D',J',d,_,B,inferInstance,ret,read,zero,?_⟩
  exact RudolphAngle8.geometry V node pr th L a ca es band C J' B hd ret no

end Frontier.RudolphLive8
end
