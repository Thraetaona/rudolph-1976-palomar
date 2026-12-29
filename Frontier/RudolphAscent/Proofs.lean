module

public import Frontier.RudolphAscent.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphAscent
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
  Frontier.RudolphHeightBoundary Frontier.RudolphTube Frontier.RudolphDiskGluing
  Frontier.RudolphZeroSurgery Frontier.RudolphZZNeat Frontier.RudolphFilled
  Frontier.RudolphShiftHomology Frontier.RudolphCircle Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphMonodromy Frontier.RudolphPageTower Frontier.RudolphMeridianLog
open Frontier.RudolphJoint Frontier.RudolphCapPage
open scoped Topology
noncomputable section

variable {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
open Frontier.RudolphBookSatellite Frontier.RudolphSeamOrbit
open Frontier.RudolphSpine Frontier.RudolphPatternChart Frontier.RudolphBookActual
  Frontier.RudolphBookSum Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphBookAnnuli Frontier.RudolphHandlePeriods Frontier.RudolphSeamPaths

open Frontier.RudolphSmoothSigned Frontier.RudolphCircle
open Frontier.RudolphOutcome Frontier.RudolphRings Frontier.RudolphRevolve
  Frontier.RudolphSeamLift Frontier.RudolphSeamAffine Frontier.RudolphYLine
  Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphSeamCriteria
  Frontier.RudolphLagFinish Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters
  Frontier.RudolphPageH1 Frontier.RudolphStokes Frontier.RudolphSeamExact Frontier.RudolphSeamLines
  Frontier.RudolphAlternative Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphCaps
  Frontier.RudolphPageDual Frontier.RudolphOriented Frontier.RudolphTowers


open Frontier.RudolphDual4Rank Frontier.RudolphDual4Compact Frontier.RudolphAtlas4
open Frontier.RudolphZSurface Frontier.RudolphPlaces
open scoped Classical

open Frontier.RudolphTested Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Rim Frontier.RudolphHandle4Cycles
  Frontier.RudolphBook4Join Frontier.RudolphBook4Model

open Frontier.RudolphLinked Frontier.RudolphBook4Induct Frontier.RudolphResolution

set_option maxHeartbeats 1600000 in
theorem supply : Supply_Stmt := by
  intro n m p prime kn idx pos G v ζ rev ρ W A xs k d sel ext cap sources hs sum
  obtain ⟨d',e,r,neat,eq,tube,rest⟩ := ext
  refine ⟨d',e,r,neat,eq,tube,?_⟩
  filter_upwards [RudolphBook4Join.layout sum (fun j => (sources.1.2 j).1.1) neat.1 tube]
    with a info
  obtain ⟨ha,lt,s,S,compact,i,j,layout⟩ := info
  obtain ⟨_,_,_,slopes,cK,cA,le,_,fg,x,mem,coord,loops⟩ := rest a ha lt
  let _ := fg x.val
  refine ⟨ha,lt,slopes,cK,cA,le,x,mem,coord,?_,?_⟩
  · intro b
    obtain ⟨t,ht,_,_,_,_,st⟩ := loops b
    exact ⟨t,ht,st,RudolphLinked.link sel cap hs neat.1 tube ha lt le _ st b ht⟩
  obtain ⟨t,ht,_,_,_,_,st⟩ := loops s
  obtain ⟨Q,fit,mat,_,hist⟩ := RudolphBookActual.actual sources layout
  exact ⟨s,S,compact,i,j,t,Q,layout,fit,mat,ht,
    RudolphLinked.link sel cap hs neat.1 tube ha lt le _ st s ht Q mat,hist⟩

theorem ascent : Ascent_Stmt :=
  @fun _ K a alg nt di _ idx pos ct k d hs hd =>
  let result := RudolphResolution.resolution K a alg nt di idx pos ct k d hs hd
  ⟨result.1,
    Exists.elim result.2 fun G data =>
    Exists.elim data fun p data =>
    Exists.elim data fun prime data =>
    let _ := prime
    Exists.elim data fun ζ data =>
    Exists.elim data fun rev facts =>
    ⟨G,p,prime,ζ,rev,facts.1,facts.2.1,facts.2.2.1,
      (facts.2.2.2.and (RudolphBook4Induct.family G)).mono fun _ h =>
      ⟨h.1.1,h.1.2.1,Exists.elim h.2 fun W data =>
        Exists.elim data fun A use => ⟨W,A,use.1,
          mount facts.1 (RudolphOutcome.transport facts.2.2.1 use.1),use.2.1,
          fun bin => (use.2.2 k hs bin).1,
          supply facts.1 facts.2.1 facts.2.2.1 use.1 hs⟩⟩⟩⟩

end
end Frontier.RudolphAscent
