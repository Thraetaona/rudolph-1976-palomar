module

public import Frontier.RudolphBinding5.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphBinding5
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


set_option maxHeartbeats 2300000 in
theorem exhibit : Exhibit_Stmt := by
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
  obtain ⟨t₂,cp,thick⟩ := RudolphThick5.slice tube ha lt reg hh.1.1 D
  let _ := RudolphThick5.connected path result.2.2.1 reg mer.one D
  obtain ⟨U,r,info,localU,pl,ind⟩ := RudolphJoin5.join G J pageFacts.1 D V stable.1
  let sites := fun i => {y : Slice Z (full d' e a) h | (J y).val ∈ Set.range (V i).family.place}
  have sec : Sections U sites := by
    refine ⟨localU,?_⟩
    intro i j ne
    exact Set.disjoint_left.mpr (fun {y} hi hj =>
      Set.disjoint_left.mp ((RudolphCaps5Cuts.disjoint stable.1).1 i j ne) hi hj)
  refine ⟨deg,Z,mer,reg,h,hh.1,hh.2.1,J,D,pageFacts.1,pageFacts.2.1,pageFacts.2.2.1,
    V,stable,RudolphCaps5Open.cover stable,U,r,info,sec,pl,ind,?_,?_⟩
  · intro P base k field
    have ranges : Ranges P U := ⟨base.bound,base.access,fun i => (info i).2.2.2.2,base.span,base.inside⟩
    exact RudolphHandle4Tests.test (G.label.numeric G.D.block) G.nz ranges k field (Or.inr ind)
  intro P patch attached sees
  exact RudolphHandles5Patch.assemble thick sel sec (fun i => (info i).2.2.2.2) patch attached sees

theorem bound : Bound_Stmt := by
  intro n K a alg nt di m idx pos ct k d hs hd
  obtain ⟨scope,G,p,prime,ζ,rev,sel,ext,cap,prior⟩ :=
    RudolphCaps5Aligned.aligned K a alg nt di idx pos ct k d hs hd
  let _ := prime
  refine ⟨scope,G,p,prime,ζ,rev,sel,ext,cap,?_⟩
  filter_upwards [prior,RudolphSplice5Books.actual G,RudolphSplice5Books.subbooks G]
    with ρ facts binary more
  obtain ⟨ins,im,W,A,src,built,mt,sm,glue,linked⟩ := facts
  have bin := binary W A src
  have sum := glue bin
  have supply := linked sum
  exact ⟨ins,im,W,A,src,built,mt,sm,bin,sum,more W A src (fun j => (sm j).1),
    supply.1,exhibit sel hs supply.2⟩

end
end Frontier.RudolphBinding5
