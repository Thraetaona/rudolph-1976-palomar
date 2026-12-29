module

public import Frontier.RudolphLinked.Statements
public import Frontier.RudolphTested.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphLinked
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

set_option maxHeartbeats 1600000 in
theorem link : Link_Stmt :=
  @fun _ _ _ _ _ _ _ G _ _ _ sel cap _ _ _ _ _ _ hs hd tube ha lt le _ _ t st s eq Q mat =>
  let vanish := RudolphSlit.uncapped hs hd tube ha lt mat
  ⟨vanish,
  Exists.elim (cap tube ha lt le t st s eq Q mat) fun B data =>
  ⟨B,data.1,data.2.1,
    Exists.elim data.2.2 fun _ ext =>
    Exists.elim ext.2.2.2 fun deg more =>
    Exists.elim more fun Z more =>
    Exists.elim more fun mer more =>
    Exists.elim more fun reg more =>
    Exists.elim more.2 fun h facts =>
    Exists.elim facts.2.2.1 fun J hj =>
    Exists.elim facts.2.2.2 fun D act =>
    let keep := act.1 vanish
    ⟨deg,Z,mer,reg,RudolphDual4Compact.sufficient le reg (l := AddMonoidHom.id ℤ)
        (u := 1) rfl facts.1 more.1.1,h,facts.1,facts.2.1,J,D,hj,keep,
      RudolphTested.test (F := B) sel keep act.2.2.1 act.2.2.2,fun hist =>
      ⟨act.2.1 hist,
        Exists.elim (RudolphHandle4Rim.actual G (D := B) hist J hj D) fun U data =>
        Exists.elim data fun r info =>
        ⟨U,r,info.1,fun P ranges => info.2 P ranges _ inferInstance⟩⟩⟩⟩⟩

end
end Frontier.RudolphLinked
