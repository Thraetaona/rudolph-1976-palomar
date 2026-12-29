module

public import Frontier.RudolphFinish9.Statements

@[expose] public section


section
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.RudolphLeast9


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


set_option maxHeartbeats 65000000
theorem defect : Defect_Stmt := by
  intro n m' p prime kn idx pos' G v ζ rev d e a le x t deg Z m reg h F D P E₀ V I rad tube ha lt path based good J stable data
  unfold Least9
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
  let barrier := RudolphRecord8.block (check.2.1 l hl) sign
  refine ⟨l,hl,mismatch.1,sign,mismatch.2.2.1,mismatch.2.2.2.1,
    barrier,?_,mismatch.2.2.2.2⟩
  let _ := fin
  have setup := RudolphLive8.prep tube ha lt path based m reg good H D R i fin above moves
  let _ := setup.1
  let _ := setup.2.1
  let _ := setup.2.2.1
  have hs : 0 < s := Nat.pos_of_ne_zero (by
    intro h₀
    apply info.2.2.1
    rw [h₀,Nat.cast_zero])
  let ζ₀ := RudolphOnSheets.motion p (r+1) (B₀.copies l) (H.π (cls t)) (j₀ (z l)).val
  exact RudolphLimit9.live (W := LinearMap.range f₁) (P := pts l hl) stable setup.2.2.2.2 setup.2.2.2.1 L c start.1 (check.1 l hl).1 (down l)
    (moves ζ₀) hs (RudolphWeight9D.free R) barrier
end Frontier.RudolphLeast9
end
end

section
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphStage9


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
theorem active : Active_Stmt := by
  intro n m p prime kn idx pos G v ζ rev W A k d ρ xs di counts sel ext cap sources locked clean hs sum
  obtain ⟨d',e,r,neat,eq,tube,rest⟩ := ext
  refine ⟨d',e,r,neat,eq,tube,?_⟩
  have ready := fun j => (sources.1.2 j).1.1
  filter_upwards [RudolphConnector9.layout sum ready neat.1 tube] with a info
  obtain ⟨ha,lt,s,S,compact,i,j,layout,linked9⟩ := info
  have linked := RudolphConnector9.forgetLink linked9
  obtain ⟨_,_,_,slopes,_,_,le,_,fg,x,mem,coord,loops⟩ := rest a ha lt
  let _ := fg x.val
  obtain ⟨t,ht,_,_,_,_,st⟩ := loops s
  obtain ⟨Q,fit,mat,_,hist⟩ := RudolphBookActual.actual sources layout
  have vanish := RudolphSlit.uncapped hs neat.1 tube ha lt mat
  refine ⟨ha,lt,slopes,le,x,mem,coord,s,S,compact,i,j,t,Q,layout,linked9,fit,mat,ht,vanish,?_⟩
  refine Exists.elim (cap tube ha lt le _ st s ht Q mat) ?_
  intro B b
  refine ⟨B,b.1,hist B b.1,b.2.1,?_⟩
  refine Exists.elim b.2.2 ?_
  intro P law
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
  obtain ⟨leaves,mapY,roots,eqMap,pin⟩ := RudolphDisk8.pin layout fit linked P law.1 J
  have conf := RudolphLine8.line (G := G) (ρ := ρ) ready locked tube ha lt layout fit b.1 P
    law.1 law.2.2.1 roots
  obtain ⟨V,captured,align⟩ := RudolphRoot8.exactSelect conf J hj D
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
  have closing : RudolphSurface7IWall.Closing V y := by
    obtain ⟨u,free,sum0⟩ := pin paths
    refine RudolphOrder8.close (G := G) (V := V) paths u sum0 ?_
    intro k c
    have eq' : seam (V (G.label.root k).val) RudolphBookCyclic.inner c = mapY.comp (leaves k) := by
      apply ContinuousMap.ext
      intro z
      apply J.injective
      exact Subtype.ext (Subtype.ext (Subtype.ext ((align k c z).trans (eqMap _).symm)))
    rw [eq']
    exact free k
  refine ⟨U,r₀,info,sec,pl,ind,?_,y,paths,f,graph,closing,?_⟩
  · intro Q base k field
    have ranges : Ranges Q U := ⟨base.bound,base.access,fun i => (info i).2.2.2.2,base.span,base.inside⟩
    exact RudolphHandle4Tests.test (G.label.numeric G.D.block) G.nz ranges k field (Or.inr ind)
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
        RudolphLeast9.defect (F := B) tube ha lt path b.2.1 hh.1.1 stable <|
        RudolphDefect7.defect (F := B) di counts sel (RudolphCensus7.census (F := B) tube ha lt hh.1 path b.2.1 complete stable calculus sp pol Q' rel T I)⟩)
  left
  have empty : IsEmpty (Fin m) := ⟨fun j =>
    hn (Nat.zero_le _ |>.trans_lt (G.label.root j).val.isLt)⟩
  intro i
  rw [← counts i]
  simp [RudolphSmooth.count]



end Frontier.RudolphStage9
end
end

section
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphFinish9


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
theorem current : Current_Stmt := by
  intro n K a alg nt di m idx pos ct k d hs hd
  obtain ⟨_,G,p,prime,ζ,rev,sel,ext,cap,prior⟩ := ascent K a alg nt di idx pos ct k d hs hd
  let _ := prime
  have towers := Filter.eventually_all.mpr (fun i => RudolphTower9.tower _ _ _ (G.rep i).tower)
  refine ⟨RudolphAnnulus8M.compare,RudolphAnnulus8M.ray,RudolphClassical6Types.canonical,
    (RudolphAscent.ascent K a alg nt di idx pos ct k d hs hd).1,G,p,prime,ζ,rev,sel,ext,cap,?_⟩
  filter_upwards [prior,towers,RudolphSigned8.sources G] with ρ facts towers init
  obtain ⟨installed,image,_⟩ := facts
  obtain ⟨W,A,sources,signs⟩ := init
  have piece (j : Fin m) :
      ∃ B : RudolphBookGlue.Book (Piece W j),
        Marked (W j) (1/4) 0 B ∧ RudolphCord8.Attached (pos j) (G.rep (idx j)).a ρ (G.rep (idx j)).ts B ∧
        RudolphReturn7F.Rotational B (RudolphHandles5Socket.faceSet (W j) (1/4)) ∧
        (let R := G.rep (idx j)
         ∃ h C, RudolphSignedBook.Transports (RudolphBookNest.model R.a ρ R.ts) (W j) (1/4) (pos j) h ∧
           RudolphSignedBook.Preserves h C B ∧ RudolphTower9.Complete R.m R.a ρ R.ts C) := by
    obtain ⟨u,tr⟩ := (sources.1.2 j).2
    obtain ⟨C,hC,tC,detail⟩ := towers (idx j)
    obtain ⟨B,hB,pres⟩ := tr.2 _ _ hC
    rw [show RudolphSignedBook.oriented (pos j) 0 = 0 by cases pos j <;> simp [RudolphSignedBook.oriented]] at hB
    exact ⟨B,hB,RudolphCord8.transfer tr pres tC.1,RudolphReturn7I.transport tr pres tC.2,u,C,tr,pres,detail⟩
  choose B hB using piece
  have src : Sources G ρ W B := ⟨sources.1,fun j => ⟨(hB j).1,weak (RudolphHandles5Nest.weak (RudolphCaps5Sweep.rooted (RudolphSurface7QSigned.locked (RudolphCord8.forget (hB j).2.1))))⟩⟩
  have grove := RudolphConnector9.assemble RudolphMotion8.mobility (W := W) (Y := occurrence K idx pos)
    (fun j => ⟨(sources.1.2 j).1.1.1,(signs j).2⟩) k hs
  exact ⟨installed,image,W,B,src,(fun j => (signs j).2),(fun j => (hB j).2.2.2),grove,
    RudolphStage9.active (ρ := ρ) di ct sel ext cap src (fun j => (hB j).2.1)
      (fun j => (hB j).2.2.1) hs grove⟩


end Frontier.RudolphFinish9
end
end
