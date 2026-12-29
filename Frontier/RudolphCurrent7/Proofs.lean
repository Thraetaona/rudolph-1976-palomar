module

public import Frontier.RudolphCurrent7.Statements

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
namespace Frontier.RudolphCurrent7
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

set_option maxHeartbeats 6200000 in
theorem active : Active_Stmt := by
  intro n m p prime kn idx pos G v ζ rev W A k d ρ xs counts sel ext cap sources locked clean hs sum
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
  have conf := RudolphSurface7RSites.line (G := G) (ρ := ρ) ready locked tube ha lt layout fit b.1 P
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
  have ct := counted (F := B) tube ha lt hh.1 rank use
  obtain ⟨V,captured⟩ := RudolphSurface7TSelect.exactSelect conf J hj D
  have stable := captured.1
  have adjacent := RudolphSurface7TSelect.adjacent captured
  have path := (RudolphFilled.body xs k d' hs neat.1 e r tube a ha lt).2.2.2.1
  obtain ⟨t₂,cp,thick⟩ := RudolphThick5.slice tube ha lt reg hh.1.1 D
  let _ := RudolphThick5.connected path b.2.1 reg mer.one D
  have complete := RudolphCensus5.census (F := B) tube ha lt hh.1 path b.2.1 sel ct
  have pageFix := RudolphReturn7J.cap ready clean tube ha lt layout fit b.1 P law.1 law.2.2.1
  have pol := RudolphReturn7J.polar (R := D) pageFix hj G.nz (stable.2.2.2 G.S dvd_rfl).2.2
  have sp := RudolphReturn7E.split (R := D) (RudolphReturn7J.forget pageFix) hj G.nz stable.2.2.1
    (stable.2.2.2 G.S dvd_rfl).2.2
  have two := RudolphCaps5Open.cover stable
  have calculus : RudolphOrbit5.Calculus (trim V) := RudolphOrbit5.calculus two
  refine ⟨deg,Z,mer,reg,h,hh.1,hh.2.1,J,D,hj,keep,complete,V,stable,captured,adjacent,sp,pol,two,calculus,?_⟩
  obtain ⟨U,r₀,info,localU,pl,ind⟩ := RudolphJoin5.join G J hj D V stable.1
  let sites := fun i => {y : Slice Z (full d' e a) h | (J y).val ∈ Set.range (V i).family.place}
  have sec : Sections U sites := by
    refine ⟨localU,?_⟩
    intro i j ne
    exact Set.disjoint_left.mpr (fun {y} hi hj =>
      Set.disjoint_left.mp ((RudolphCaps5Cuts.disjoint stable.1).1 i j ne) hi hj)
  let y := Classical.arbitrary (Slice Z (full d' e a) h)
  let paths := fun z => PathConnectedSpace.somePath y z
  obtain ⟨f,graph⟩ := RudolphSurface6LGraph.graph stable paths
  refine ⟨U,r₀,info,sec,pl,ind,?_,y,paths,f,graph,?_⟩
  · intro Q base k field
    have ranges : Ranges Q U := ⟨base.bound,base.access,fun i => (info i).2.2.2.2,base.span,base.inside⟩
    exact RudolphHandle4Tests.test (G.label.numeric G.D.block) G.nz ranges k field (Or.inr ind)
  intro closing
  by_cases hn : 0 < G.N
  · right
    exact (by
      have sk : (G.S : GaloisField p 2) ≠ 0 := by
        intro h
        apply sel.2.2.2.1
        rwa [ZMod.natCast_eq_zero_iff,← CharP.cast_eq_zero_iff (GaloisField p 2) p]
      obtain ⟨P',pa,atc,sees⟩ := RudolphSurface7KFinish.initial stable hj graph hn sk adjacent closing
      obtain ⟨Q',rel,⟨I⟩,T,reads⟩ := RudolphHandles5Patch.assemble thick sel sec
        (fun i => (info i).2.2.2.2) pa atc sees
      exact ⟨P',Q',pa,atc,sees,rel,T,I,reads,
        RudolphCensus7.census (F := B) tube ha lt hh.1 path b.2.1 complete stable calculus sp pol Q' rel T I⟩)
  left
  have empty : IsEmpty (Fin m) := ⟨fun j =>
    hn (Nat.zero_le _ |>.trans_lt (G.label.root j).val.isLt)⟩
  intro i
  rw [← counts i]
  simp [RudolphSmooth.count]

set_option maxHeartbeats 3200000 in
theorem current : Current_Stmt := by
  intro n K a alg nt di m idx pos ct k d hs hd
  obtain ⟨scope,G,p,prime,ζ,rev,sel,ext,cap,prior⟩ := ascent K a alg nt di idx pos ct k d hs hd
  let _ := prime
  have towers := Filter.eventually_all.mpr (fun i => RudolphSurface7VRound.tower _ _ _ (G.rep i).tower)
  refine ⟨RudolphClassical6Types.canonical,scope,RudolphClassical7Surgery.bridge,
    RudolphClassical7Surgery.classes,RudolphClassical7Surgery.equal,RudolphClassical7Widen.free,
    RudolphClassical7Widen.difference,RudolphStationary7.resolve,G,p,prime,ζ,rev,sel,ext,cap,?_⟩
  filter_upwards [prior,towers,RudolphSplice5Books.actual G,RudolphSplice5Books.subbooks G]
    with ρ facts towers binary more
  obtain ⟨installed,image,W,A,sources,_,indep,bin,_⟩ := facts
  have piece (j : Fin m) :
      ∃ B : RudolphBookGlue.Book (Piece W j),
        Marked (W j) (1/4) 0 B ∧ RudolphSurface7QSigned.Signed (G.rep (idx j)).a ρ (G.rep (idx j)).ts B ∧
        RudolphReturn7F.Rotational B (RudolphHandles5Socket.faceSet (W j) (1/4)) := by
    obtain ⟨_,tr⟩ := (sources.1.2 j).2
    obtain ⟨C,hC,tC⟩ := towers (idx j)
    obtain ⟨B,hB,pres⟩ := tr.2 _ _ hC
    rw [show RudolphSignedBook.oriented (pos j) 0 = 0 by cases pos j <;> simp [RudolphSignedBook.oriented]] at hB
    exact ⟨B,hB,RudolphSurface7VRound.carry tr pres tC⟩
  choose B hB using piece
  have src : Sources G ρ W B := ⟨sources.1,fun j => ⟨(hB j).1,weak (RudolphHandles5Nest.weak (RudolphCaps5Sweep.rooted (RudolphSurface7QSigned.locked (hB j).2.1)))⟩⟩
  have choice := binary W B src
  have sum := bin choice
  exact ⟨installed,image,W,B,src,build (fun j => RudolphHandles5Nest.weak (RudolphCaps5Sweep.rooted (RudolphSurface7QSigned.locked (hB j).2.1))),
    mount sel (RudolphOutcome.transport cap src),indep,choice,sum,more W B src (fun j => (indep j).1),
    supply sel ext cap src hs sum,active (ρ := ρ) ct sel ext cap src (fun j => (hB j).2.1)
      (fun j => (hB j).2.2) hs sum⟩


end Frontier.RudolphCurrent7
end
