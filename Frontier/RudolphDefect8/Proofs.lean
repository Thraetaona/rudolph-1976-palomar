module

public import Frontier.RudolphDefect8.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.RudolphDefect8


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

open Frontier.RudolphFusion Frontier.RudolphCounted
  Frontier.RudolphCaps5Actual Frontier.RudolphCaps5Mount Frontier.RudolphMarked5
attribute [local instance] RudolphDefect7.quotientFinite

set_option maxHeartbeats 15500000 in
theorem defect : Defect_Stmt := by
  intro n m' p prime kn idx pos' G v ζ rev d e a le x t deg Z m reg h F D P E₀ V I data
  unfold Defect8
  intro E α
  refine Exists.elim (data) ?_
  intro T rest0
  refine Exists.elim rest0 ?_
  intro r rest1
  refine Exists.elim rest1 ?_
  intro s info
  refine ⟨T,r,s,?_⟩
  intro M C
  refine ⟨info.1,info.2.1,info.2.2.1,info.2.2.2.1,?_⟩
  refine Exists.elim (info.2.2.2.2) ?_
  intro U rest0
  refine Exists.elim rest0 ?_
  intro B rest1
  refine Exists.elim rest1 ?_
  intro H rest
  let _ := H.add
  let _ := H.top
  refine ⟨U,B,H,?_⟩
  intro _ _
  refine ⟨rest.1,rest.2.1,?_⟩
  intro f Y j₀ N k
  refine Exists.elim (rest.2.2) ?_
  intro R rest0
  refine Exists.elim rest0 ?_
  intro i rest1
  refine Exists.elim rest1 ?_
  intro fin act
  let real := act.2.2.2.2.1
  let above := act.2.1
  let moves := act.2.2.1
  refine ⟨R,i,fin,act.1,above,moves,act.2.2.2.1,real,?_⟩
  refine Exists.elim (act.2.2.2.2.2) ?_
  intro c rest0
  refine Exists.elim rest0 ?_
  intro q rest1
  refine Exists.elim rest1 ?_
  intro ω start
  let forms := start.2.2.2.2.2.2
  refine ⟨c,q,ω,start.1,start.2.1,start.2.2.1,start.2.2.2.1,start.2.2.2.2.1,start.2.2.2.2.2.1,?_⟩
  intro b f₁ B₀ W₀
  refine ⟨forms.1,forms.2.1,forms.2.2.1,forms.2.2.2.1,?_⟩
  refine Exists.elim (forms.2.2.2.2) ?_
  intro L rest0
  refine Exists.elim rest0 ?_
  intro w rest1
  refine Exists.elim rest1 ?_
  intro u pair
  let layers := pair.2.2
  refine ⟨L,w,u,?_⟩
  intro y P₀
  refine ⟨pair.1,pair.2.1,layers.1,layers.2.1,layers.2.2.1,?_⟩
  refine Exists.elim (layers.2.2.2) ?_
  intro base rest0
  refine Exists.elim rest0 ?_
  intro z laws
  let known := laws.2.2
  refine ⟨base,z,laws.1,laws.2.1,known.1,known.2.1,?_⟩
  refine Exists.elim (known.2.2) ?_
  intro pts facts
  refine ⟨pts,facts.1,?_⟩
  intro rims motion
  refine ⟨facts.2.1,facts.2.2.1,?_⟩
  intro down
  let check := facts.2.2.2
  refine ⟨check.1,check.2.1,?_⟩
  refine Exists.elim check.2.2 ?_
  intro fE rest0
  refine Exists.elim rest0 ?_
  intro fC conclusion
  refine ⟨fE,fC,?_,conclusion.2⟩
  intro ne
  refine Exists.elim (conclusion.1 ne) ?_
  intro l rest0
  refine Exists.elim rest0 ?_
  intro hl mismatch
  have sign := mismatch.2.1
  exact ⟨l,hl,mismatch.1,sign,mismatch.2.2.1,mismatch.2.2.2.1,
    RudolphRecord8.block (check.2.1 l hl) sign,mismatch.2.2.2.2⟩

end Frontier.RudolphDefect8
end
