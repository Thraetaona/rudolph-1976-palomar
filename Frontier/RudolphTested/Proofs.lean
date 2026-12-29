module

public import Frontier.RudolphTested.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTested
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

set_option maxHeartbeats 1300000 in
theorem test : Test_Stmt :=
  @fun n m' p prime kn idx pos G v ζ rev sel d e a le x t fg deg Z m reg h F D hold tot data =>
  Exists.elim data fun T data =>
  Exists.elim data fun r data =>
  Exists.elim data fun s info =>
  ⟨T,r,s,info.1,info.2.1,info.2.2.1,info.2.2.2.1,
    Exists.elim info.2.2.2.2.2 fun U data =>
    Exists.elim data fun B data =>
    Exists.elim data fun H rest =>
    let _ := H.add
    let _ := H.top
    let tail := rest.2.2.2
    let more := tail.2.2.2.2.2.2.2
    let up := more.1
    let kill := more.2.2.1
    ⟨U,B,H,up,kill,
      Exists.elim rest.2.2.1 fun R data =>
      Exists.elim data fun i output =>
      Exists.elim output.2.1 fun fin offer =>
      let _ := fin
      let _ : Finite (↥(values deg.ker p) × ↥(center T (p^(2*r+1)) s)) := Finite.of_equiv _ H.e
      let _ : Finite ↥(values deg.ker p) :=
        Finite.of_injective (fun a => (a,(0 : center T (p^(2*r+1)) s))) (fun _ _ e => congrArg Prod.fst e)
      let _ : Finite ↥(center T (p^(2*r+1)) s) :=
        Finite.of_injective (fun c => ((0 : values deg.ker p),c)) (fun _ _ e => congrArg Prod.snd e)
      let cover := output.2.2.2
      let above := cover.2.1
      let moves := cover.2.2.2.2.1
      let div := info.2.1
      let nz := info.2.2.1
      let tors := offer.1.1
      let num : RudolphZRoots.Numeric G.D G.S := G.label.numeric G.D.block
      ⟨R,i,fin,output.1,above,moves,
        RudolphDual4Compact.sufficient le H.reg ((H.over _).trans m.one) tail.2.2.2.1 rest.2.1.1,
        by
          intro P rel E
          refine Exists.elim (offer.2 P rel E) ?_
          intro c data
          refine Exists.elim data ?_
          intro q data
          refine Exists.elim data ?_
          intro ω start
          have hc := start.1
          have ev : Evaluates P c := start.2.1
          have rd := start.2.2.1
          have conj := start.2.2.2.1
          have diag := start.2.2.2.2.1
          have forms := start.2.2.2.2.2.2
          have keep := hold c hc
          refine ⟨c,q,ω,hc,ev,rd,conj,diag,start.2.2.2.2.2.1,forms.1,forms.2.1,forms.2.2.1,keep,?_⟩
          refine Exists.elim (forms.2.2.2 keep) ?_
          intro L data
          refine Exists.elim data ?_
          intro w data
          refine Exists.elim data ?_
          intro u pair
          have layers := pair.2.2
          refine ⟨L,w,u,pair.1,pair.2.1,layers.1,layers.2.1,layers.2.2.1,?_⟩
          intro V I
          have paths := fun j => RudolphBookLoops.seams (V j) (I.u j) P (I.a j) (I.parts j)
            (I.count j) (I.word j)
          let S := fun j => (paths j).choose
          let _ := reg.connected
          let base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) P.home.val := PathConnectedSpace.somePath _ _
          refine Exists.elim (layers.2.2.2 base S) ?_
          intro z measured
          have value (j c) : H.π (project reg base (RudolphBookLoops.based (V j) (I.u j) c (I.a j c))) =
              (H.e.symm (0,z j)).val := by
            exact (congrArg (fun q => H.π (project reg base q))
              (congrFun (paths j).choose_spec.1 c).symm).trans ((measured.1 j).2.2 c)
          refine ⟨base,z,fun j => ⟨(measured.1 j).1,(measured.1 j).2.1,value j⟩,measured.2.1,?_⟩
          intro rank
          have lag := RudolphDual4Page.lag le D.lines tot.1 ω forms.1 layers.2.2.1 rank
          have cl := RudolphSeamLines.actual sel le D tot c keep q ω rd conj diag forms.1 forms.2.1 lag measured.2.1
          let f₀ := q.toLinearMap.comp (restriction (GaloisField p 2) le D.lines 0)
          let B' := marked G.D (LinearMap.range f₀)
          have allpts := RudolphPlaces.all (r := r) (s := s) H m.one up info.2.2.2.1 kill sel.1 nz
            reg D R i tors above moves num div (fun j => (RudolphSeamExact.units num sel.2.2.2.1 j).2)
            V base I.u I.a z (fun j => ⟨(measured.1 j).2.1,value j⟩) B'.block _ cl
          refine ⟨lag,cl,fun l hl => (allpts l hl).choose,fun l hl => (allpts l hl).choose_spec,?_⟩
          intro real global
          refine Exists.elim (RudolphDual4Page.count G v p ζ rev sel le D tot c hc keep w layers.1 rank) ?_
          intro ω' result
          have go := result.2
          rw [RudolphPassage.unique result.1 rd] at go
          exact (go q conj diag forms.1 forms.2.1
            (fun l hl => useAtlas div nz output.1 pair.1 pair.2.1 layers.2.1 real _ (global l hl))).2.2⟩⟩⟩

end
end Frontier.RudolphTested
