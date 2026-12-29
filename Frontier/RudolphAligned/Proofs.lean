module

public import Frontier.RudolphAligned.Statements
public import Frontier.RudolphCounted.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphAligned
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
open Frontier.RudolphCounted

set_option maxHeartbeats 1800000 in
theorem exhibit : Exhibit_Stmt := by
  intro n m p prime kn idx pos G v ζ rev W A k d build supply
  obtain ⟨d',e,r,neat,eq,tube,small⟩ := supply
  refine ⟨d',e,r,neat,eq,tube,small.mono ?_⟩
  intro a info
  obtain ⟨ha,lt,slopes,_,_,le,x,mem,pt,_,s,S,compact,i,j,t,Q,layout,fit,mat,ht,link,history⟩ := info
  refine ⟨ha,lt,slopes,le,x,mem,pt,s,S,compact,i,j,t,Q,layout,fit,mat,ht,link.1,?_⟩
  refine Exists.elim link.2 ?_
  intro B b
  have hist := history B b.1
  refine ⟨B,b.1,hist,b.2.1,?_⟩
  refine Exists.elim b.2.2 ?_
  intro deg data
  refine Exists.elim data ?_
  intro Z data
  refine Exists.elim data ?_
  intro mer data
  refine Exists.elim data ?_
  intro reg facts
  refine Exists.elim facts.2 ?_
  intro h hh
  refine Exists.elim hh.2.2 ?_
  intro J data
  refine Exists.elim data ?_
  intro D result
  have rank := facts.1 (RudolphDomain.actual tube ha lt reg (l := AddMonoidHom.id ℤ) (u := 1) rfl hh.1)
  exact ⟨deg,Z,mer,reg,h,hh.1,hh.2.1,J,D,result.1,result.2.1,
    counted (F := B) tube ha lt hh.1 rank result.2.2.1,(result.2.2.2 hist).1,
    build layout fit b.1 J result.1 D⟩

theorem aligned : Aligned_Stmt := by
  intro n K a alg nt di m idx pos ct k d hs hd
  obtain ⟨scope,G,p,prime,ζ,rev,sel,ext,cap,prior⟩ := fusion K a alg nt di idx pos ct k d hs hd
  let _ := prime
  refine ⟨scope,G,p,prime,ζ,rev,sel,ext,cap,prior.mono ?_⟩
  intro ρ facts
  obtain ⟨installed,image,W,A,sources,built,mounted,indep,bin,sup⟩ := facts
  exact ⟨installed,image,W,A,sources,built,mounted,indep,bin,
    fun sum => ⟨sup sum,exhibit built (sup sum)⟩⟩

end
end Frontier.RudolphAligned
