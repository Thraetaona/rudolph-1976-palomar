module

public import Frontier.RudolphCaps5Aligned.Statements
public import Frontier.RudolphCounted.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Aligned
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

set_option maxHeartbeats 2400000 in
theorem exhibit : Exhibit_Stmt := by
  intro n m p prime kn idx pos G v ζ rev W A k d ρ xs sel ext cap sources locked hs sum
  obtain ⟨d',e,r,neat,eq,tube,rest⟩ := ext
  refine ⟨d',e,r,neat,eq,tube,?_⟩
  have ready := fun j => (sources.1.2 j).1.1
  filter_upwards [RudolphBook4Join.layout sum ready neat.1 tube] with a info
  obtain ⟨ha,lt,s,S,compact,i,j,layout⟩ := info
  obtain ⟨_,_,_,slopes,_,_,le,_,fg,x,mem,coord,loops⟩ := rest a ha lt
  let _ := fg x.val
  obtain ⟨t,ht,_,_,_,_,st⟩ := loops s
  obtain ⟨Q,fit,mat,_,hist⟩ := RudolphBookActual.actual sources layout
  have vanish := RudolphSlit.uncapped hs neat.1 tube ha lt mat
  refine ⟨ha,lt,slopes,le,x,mem,coord,s,S,compact,i,j,t,Q,layout,fit,mat,ht,vanish,?_⟩
  refine Exists.elim (cap tube ha lt le _ st s ht Q mat) ?_
  intro B b
  refine ⟨B,b.1,hist B b.1,b.2.1,?_⟩
  refine Exists.elim b.2.2 ?_
  intro P law
  have conf := RudolphCaps5Confine.confine (G := G) ready locked tube ha lt layout fit b.1 P
    law.1 law.2.2.1
  refine Exists.elim law.2.2.2 ?_
  intro deg data
  refine Exists.elim data ?_
  intro Z data
  refine Exists.elim data ?_
  intro mer data
  refine Exists.elim data ?_
  intro reg facts
  refine Exists.elim facts.2 ?_
  intro h hh
  refine Exists.elim hh.2.2.1 ?_
  intro J hj
  refine Exists.elim hh.2.2.2 ?_
  intro D result
  have keep := result.1 vanish
  have sufficient := RudolphDual4Compact.sufficient le reg (l := AddMonoidHom.id ℤ)
    (u := 1) rfl hh.1 facts.1.1
  have rank := sufficient (RudolphDomain.actual tube ha lt reg (l := AddMonoidHom.id ℤ) (u := 1) rfl hh.1)
  have use := RudolphTested.test (F := B) sel keep result.2.2.1 result.2.2.2
  exact ⟨deg,Z,mer,reg,h,hh.1,hh.2.1,J,D,hj,keep,
    counted (F := B) tube ha lt hh.1 rank use,RudolphCaps5Select.select conf J hj D⟩

set_option maxHeartbeats 1400000 in
theorem aligned : Aligned_Stmt := by
  intro n K a alg nt di m idx pos ct k d hs hd
  obtain ⟨scope,G,p,prime,ζ,rev,sel,ext,cap,prior⟩ := ascent K a alg nt di idx pos ct k d hs hd
  let _ := prime
  have towers := Filter.eventually_all.mpr (fun i => RudolphCaps5Sweep.sweep _ _ _ (G.rep i).tower)
  refine ⟨scope,G,p,prime,ζ,rev,sel,ext,cap,?_⟩
  filter_upwards [prior,towers] with ρ facts towers
  obtain ⟨installed,image,W,A,sources,_,indep,bin,_⟩ := facts
  have piece (j : Fin m) :
      ∃ B : RudolphBookGlue.Book (Piece W j),
        Marked (W j) (1/4) 0 B ∧ RudolphCaps5Sweep.Locked B (G.rep (idx j)).ts := by
    obtain ⟨_,tr⟩ := (sources.1.2 j).2
    obtain ⟨C,hC,tC⟩ := towers (idx j)
    obtain ⟨B,hB,pres⟩ := tr.2 _ _ hC
    rw [show RudolphSignedBook.oriented (pos j) 0 = 0 by cases pos j <;> simp [RudolphSignedBook.oriented]] at hB
    exact ⟨B,hB,(RudolphCaps5Sweep.transport tr pres tC).1⟩
  choose B hB using piece
  have src : Sources G ρ W B := ⟨sources.1,fun j => ⟨(hB j).1,weak (RudolphHandles5Nest.weak (RudolphCaps5Sweep.rooted (hB j).2))⟩⟩
  exact ⟨installed,image,W,B,src,build (fun j => RudolphHandles5Nest.weak (RudolphCaps5Sweep.rooted (hB j).2)),
    mount sel (RudolphOutcome.transport cap src),indep,bin,fun sum =>
      let sup := supply sel ext cap src hs sum
      ⟨sup,exhibit sel ext cap src (fun j => (hB j).2) hs sum⟩⟩

end
end Frontier.RudolphCaps5Aligned
