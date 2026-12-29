module

public import Frontier.RudolphReject10.Statements

@[expose] public section

section
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.RudolphReject10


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

open Frontier.RudolphLeast9
set_option maxHeartbeats 65000000

theorem eliminate : Eliminate_Stmt := by
  intro n m' p prime kn idx pos' G v ζ rev d e a le x t deg Z m reg h F D P E₀ V I data cover j
  by_contra nz
  refine Exists.elim data ?_
  intro T rest0
  refine Exists.elim rest0 ?_
  intro r rest1
  refine Exists.elim rest1 ?_
  intro s info
  refine Exists.elim info.2.2.2.2 ?_
  intro U rest0
  refine Exists.elim rest0 ?_
  intro B rest1
  refine Exists.elim rest1 ?_
  intro H rest
  let _ := H.add
  let _ := H.top
  refine Exists.elim rest.2.2 ?_
  intro R rest0
  refine Exists.elim rest0 ?_
  intro i rest1
  refine Exists.elim rest1 ?_
  intro fin act
  refine Exists.elim act.2.2.2.2.2 ?_
  intro c rest0
  refine Exists.elim rest0 ?_
  intro q rest1
  refine Exists.elim rest1 ?_
  intro ω start
  let forms := start.2.2.2.2.2.2
  refine Exists.elim forms.2.2.2.2 ?_
  intro L rest0
  refine Exists.elim rest0 ?_
  intro w rest1
  refine Exists.elim rest1 ?_
  intro u pair
  let layers := pair.2.2
  refine Exists.elim layers.2.2.2 ?_
  intro base rest0
  refine Exists.elim rest0 ?_
  intro z laws
  refine Exists.elim laws.2.2.2.2 ?_
  intro pts facts
  let check := facts.2.2.2
  refine Exists.elim check.2.2 ?_
  intro fE rest0
  refine Exists.elim rest0 ?_
  intro fC conclusion
  refine Exists.elim (conclusion.1 ⟨j,nz⟩) ?_
  intro l rest0
  refine Exists.elim rest0 ?_
  intro hl mismatch
  let blocked := mismatch.2.2.2.2.2.1
  refine Exists.elim blocked ?_
  intro cap b₀
  refine Exists.elim b₀ ?_
  intro patch b₁
  refine Exists.elim b₁ ?_
  intro cycle b₂
  refine Exists.elim b₂ ?_
  intro form b₃
  refine Exists.elim b₃ ?_
  intro blocks b₄
  refine Exists.elim b₄ ?_
  intro keys b₅
  refine Exists.elim b₅ ?_
  intro collar b₆
  refine Exists.elim b₆.2.2.2 ?_
  intro δ b₇
  refine Exists.elim b₇ ?_
  intro π b₈
  refine Exists.elim b₈ ?_
  intro action result
  let last := result.2.2.2.2.2.2.2.2
  exact last.2.2.2.2.2 (cover δ action _ result.1 last.1)

end Frontier.RudolphReject10
end
end
