module

public import Frontier.RudolphCurrent6.Statements
public import Frontier.RudolphCensus6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCurrent6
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

open Frontier.RudolphAscent Frontier.RudolphHandle4Bond Frontier.RudolphHandle4Mounted
  Frontier.RudolphBookScale Frontier.RudolphSignedBook Frontier.RudolphBookTrace

open Frontier.RudolphFusion
open Frontier.RudolphCounted Frontier.RudolphCaps5Actual Frontier.RudolphHandles5Attach
  Frontier.RudolphHandles5Patch Frontier.RudolphHandles5Detect


set_option maxHeartbeats 4000000 in
theorem active : Active_Stmt := by
  intro n m p prime kn idx pos G v ζ rev W A k d xs sel hs input
  obtain ⟨d',e,r,neat,eq,tube,small⟩ := input
  refine ⟨d',e,r,neat,eq,tube,small.mono ?_⟩
  intro a info
  obtain ⟨ha,lt,slopes,le,x,mem,pt,s,S,compact,i,j,t,Q,layout,fit,mat,ht,van,data⟩ := info
  refine ⟨ha,lt,slopes,le,x,mem,pt,s,S,compact,i,j,t,Q,layout,fit,mat,ht,van,?_⟩
  refine Exists.elim data ?_
  intro B result
  refine ⟨B,result.1,result.2.1,result.2.2.1,?_⟩
  refine Exists.elim result.2.2.2 ?_
  intro deg data
  refine Exists.elim data ?_
  intro Z data
  refine Exists.elim data ?_
  intro mer data
  refine Exists.elim data ?_
  intro reg facts
  refine Exists.elim facts ?_
  intro h hh
  refine Exists.elim hh.2.2 ?_
  intro J data
  refine Exists.elim data ?_
  intro D pageFacts
  refine Exists.elim pageFacts.2.2.2 ?_
  intro V stable
  have path := (RudolphFilled.body xs k d' hs neat.1 e r tube a ha lt).2.2.2.1
  refine ⟨deg,Z,mer,reg,h,hh.1,hh.2.1,J,D,pageFacts.1,pageFacts.2.1,pageFacts.2.2.1,
    V,stable.1,stable.2.1,stable.2.2.1,?_⟩
  obtain ⟨U,r',facts,sec,placed,ind,allP,assemble⟩ := stable.2.2.2
  let _ := (RudolphThick5.slice tube ha lt reg hh.1.1 D).1
  let _ := RudolphThick5.connected path result.2.2.1 reg mer.one D
  let y := Classical.arbitrary (Slice Z (full d' e a) h)
  let paths := fun z => PathConnectedSpace.somePath y z
  obtain ⟨f,graph⟩ := RudolphSurface6LGraph.graph stable.1 paths
  refine ⟨U,r',facts,sec,placed,ind,allP,y,paths,f,graph,?_⟩
  intro g L good crossed edges cap
  obtain ⟨P,pa,atc,sees⟩ := RudolphSurface6MWeight.initial (G := G) (g := g) sel sec graph good crossed edges cap
  obtain ⟨Q',rel,⟨I⟩,T,reads⟩ := assemble P pa atc sees
  exact ⟨P,Q',pa,atc,sees,rel,T,I,reads,
    RudolphCensus6.census (F := B) tube ha lt hh.1 path result.2.2.1 pageFacts.2.2.1
      stable.1 stable.2.2.1 Q' rel T I⟩

theorem current : Current_Stmt := by
  intro n K a alg nt di m idx pos ct k d hs hd
  obtain ⟨scope,G,p,prime,ζ,rev,sel,ext,cap,prior⟩ :=
    RudolphCurrent5.current K a alg nt di idx pos ct k d hs hd
  let _ := prime
  refine ⟨RudolphClassical6Types.canonical,scope,RudolphFailure6.failure,G,p,prime,ζ,rev,sel,ext,cap,prior.mono ?_⟩
  rintro ρ ⟨ins,im,W,A,src,built,mt,sm,bin,sum,reindexed,supply,link⟩
  exact ⟨ins,im,W,A,src,built,mt,sm,bin,sum,reindexed,supply,active sel hs link⟩

end
end Frontier.RudolphCurrent6
