module

public import Frontier.RudolphCurrent8.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphCurrent8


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


open Frontier.RudolphTested Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Rim Frontier.RudolphHandle4Cycles
  Frontier.RudolphBook4Join Frontier.RudolphBook4Model

open Frontier.RudolphLinked Frontier.RudolphBook4Induct Frontier.RudolphResolution

open Frontier.RudolphAscent Frontier.RudolphHandle4Bond Frontier.RudolphHandle4Mounted
  Frontier.RudolphBookScale Frontier.RudolphSignedBook Frontier.RudolphBookTrace

open Frontier.RudolphFusion
open Frontier.RudolphCounted Frontier.RudolphCaps5Actual Frontier.RudolphHandles5Attach
  Frontier.RudolphHandles5Patch Frontier.RudolphHandles5Detect


set_option maxHeartbeats 6600000


set_option maxHeartbeats 4600000 in
theorem current : Current_Stmt := by
  intro n K a alg nt di m idx pos ct k d hs hd
  obtain ⟨_,G,p,prime,ζ,rev,sel,ext,cap,prior⟩ := ascent K a alg nt di idx pos ct k d hs hd
  let _ := prime
  have towers := Filter.eventually_all.mpr (fun i => RudolphSurface7VRound.tower _ _ _ (G.rep i).tower)
  refine ⟨G,p,prime,ζ,rev,sel,ext,cap,?_⟩
  filter_upwards [prior,towers,RudolphSigned8.sources G] with ρ facts towers init
  obtain ⟨installed,image,_⟩ := facts
  obtain ⟨W,A,sources,signs⟩ := init
  have piece (j : Fin m) :
      ∃ B : RudolphBookGlue.Book (Piece W j),
        Marked (W j) (1/4) 0 B ∧ RudolphCord8.Attached (pos j) (G.rep (idx j)).a ρ (G.rep (idx j)).ts B ∧
        RudolphReturn7F.Rotational B (RudolphHandles5Socket.faceSet (W j) (1/4)) := by
    obtain ⟨_,tr⟩ := (sources.1.2 j).2
    obtain ⟨C,hC,tC⟩ := towers (idx j)
    obtain ⟨B,hB,pres⟩ := tr.2 _ _ hC
    rw [show RudolphSignedBook.oriented (pos j) 0 = 0 by cases pos j <;> simp [RudolphSignedBook.oriented]] at hB
    exact ⟨B,hB,RudolphCord8.transfer tr pres tC.1,RudolphReturn7I.transport tr pres tC.2⟩
  choose B hB using piece
  have src : Sources G ρ W B := ⟨sources.1,fun j => ⟨(hB j).1,weak (RudolphHandles5Nest.weak (RudolphCaps5Sweep.rooted (RudolphSurface7QSigned.locked (RudolphCord8.forget (hB j).2.1))))⟩⟩
  have grove := RudolphForest8.assemble RudolphMotion8.mobility (W := W) (Y := occurrence K idx pos)
    (fun j => ⟨(sources.1.2 j).1.1.1,(signs j).2⟩) k hs
  exact ⟨installed,image,W,B,src,(fun j => (signs j).2),grove,
    RudolphActive8.active (ρ := ρ) di ct sel ext cap src (fun j => (hB j).2.1)
      (fun j => (hB j).2.2) hs grove⟩

end Frontier.RudolphCurrent8
end
