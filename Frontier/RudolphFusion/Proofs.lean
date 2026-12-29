module

public import Frontier.RudolphFusion.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFusion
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

theorem build : Build_Stmt := by
  intro n m kn idx pos G W A strong e a side P _ _ i j layout Q fit d B cap Z h x J hj D Y
  have hist := RudolphHandle4Mounted.install (G := G) strong layout fit cap
  obtain ⟨U,r,hr⟩ := RudolphHandle4Mounted.actual G hist J hj D
  refine ⟨U,r,hr,?_⟩
  intro P base
  have ranges : Ranges P U := ⟨base.bound,base.access,fun i => (hr i).2.2.2.2,base.span,base.inside⟩
  exact RudolphHandle4Tests.test (G.label.numeric G.D.block) G.nz ranges

set_option maxHeartbeats 1400000 in
theorem fusion : Fusion_Stmt := by
  intro n K a alg nt di m idx pos ct k d hs hd
  obtain ⟨scope,G,p,prime,ζ,rev,sel,ext,cap,prior⟩ := ascent K a alg nt di idx pos ct k d hs hd
  let _ := prime
  have towers := Filter.eventually_all.mpr (fun i => RudolphHandle4Bond.tower _ _ _ (G.rep i).tower)
  refine ⟨scope,G,p,prime,ζ,rev,sel,ext,cap,?_⟩
  filter_upwards [prior,towers] with ρ facts towers
  obtain ⟨installed,image,W,A,sources,_,indep,bin,_⟩ := facts
  have piece (j : Fin m) :
      ∃ B : RudolphBookGlue.Book (Piece W j),
        Marked (W j) (1/4) 0 B ∧ Strong B (G.rep (idx j)).ts 0 := by
    obtain ⟨_,tr⟩ := (sources.1.2 j).2
    obtain ⟨C,hC,tC⟩ := towers (idx j) 0
    obtain ⟨B,hB,pres⟩ := tr.2 _ _ hC
    rw [show RudolphSignedBook.oriented (pos j) 0 = 0 by cases pos j <;> simp [RudolphSignedBook.oriented]] at hB
    exact ⟨B,hB,RudolphHandle4Bond.transfer tC (RudolphBookScale.preserve pres)⟩
  choose B hB using piece
  have src : Sources G ρ W B := ⟨sources.1,fun j => ⟨(hB j).1,weak (hB j).2⟩⟩
  exact ⟨installed,image,W,B,src,build (fun j => (hB j).2),
    mount sel (RudolphOutcome.transport cap src),indep,bin,supply sel ext cap src hs⟩

end
end Frontier.RudolphFusion
