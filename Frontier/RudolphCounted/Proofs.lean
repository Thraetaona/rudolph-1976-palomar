module

public import Frontier.RudolphCounted.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCounted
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
open Set Topology
variable {X G : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [AddGroup G] [TopologicalSpace G] {x : X}

private lemma reverseHeight {π : Travel x →+ G} {W : FiberBundleCore X X G}
    (r : Regular π W) {l : G →+ ℤ} [Finite l.ker] (v : G) (hv : l v = 1)
    {h : W.TotalSpace → ℝ} (hh : Good W l h) : Both W l h := by
  let _ : Finite (-l).ker := by
    apply finite_coe_iff.mpr
    apply (finite_coe_iff.mp (inferInstance : Finite l.ker)).subset
    intro g hg
    change -l g = 0 at hg
    exact neg_eq_zero.mp hg
  refine ⟨hh,assemble r (-v) ?_ hh.1.neg ?_⟩
  · simp [hv]
  intro g y
  simp only [Pi.neg_apply,AddMonoidHom.neg_apply,hh.2.1 g y,Int.cast_neg]
  ring

set_option maxHeartbeats 1800000 in
theorem counted : Counted_Stmt :=
  @fun _ _ p _ _ _ _ _ _ _ _ _ _ _ _ _ t deg _ m _ _ _ _ _ tube ha lt both rank data =>
  Exists.elim data fun T data =>
  Exists.elim data fun r data =>
  Exists.elim data fun s info =>
  ⟨T,r,s,info.1,info.2.1,info.2.2.1,info.2.2.2.1,
    Exists.elim info.2.2.2.2 fun U data =>
    Exists.elim data fun B data =>
    Exists.elim data fun H rest =>
    let _ := H.add
    let _ := H.top
    ⟨U,B,H,rest.1,rest.2.1,
      Exists.elim rest.2.2 fun R data =>
      Exists.elim data fun i output =>
      Exists.elim output fun fin act =>
      let _ := fin
      let _ : Finite (↥(values deg.ker p) × ↥(center T (p^(2*r+1)) s)) := Finite.of_equiv _ H.e
      let _ : Finite ↥(values deg.ker p) :=
        Finite.of_injective (fun a => (a,(0 : center T (p^(2*r+1)) s))) (fun _ _ e => congrArg Prod.fst e)
      let _ : Finite ↥(center T (p^(2*r+1)) s) :=
        Finite.of_injective (fun c => ((0 : values deg.ker p),c)) (fun _ _ e => congrArg Prod.snd e)
      let hu := (H.over (cls t)).trans m.one
      let hh := reverseHeight H.reg _ hu (RudolphHeight.pullback m both.1 H)
      let real := act.2.2.2.1 (RudolphDomain.actual tube ha lt H.reg hu hh)
      ⟨R,i,fin,act.1,act.2.1,act.2.2.1,rank,real,
        fun P rel E =>
        Exists.elim (act.2.2.2.2 P rel E) fun c data =>
        Exists.elim data fun q data =>
        Exists.elim data fun ω start =>
        let forms := start.2.2.2.2.2.2
        ⟨c,q,ω,start.1,start.2.1,start.2.2.1,start.2.2.2.1,start.2.2.2.2.1,start.2.2.2.2.2.1,
          forms.1,forms.2.1,forms.2.2.1,forms.2.2.2.1,
          Exists.elim forms.2.2.2.2 fun L data =>
          Exists.elim data fun w data =>
          Exists.elim data fun u pair =>
          let layers := pair.2.2
          ⟨L,w,u,pair.1,pair.2.1,layers.1,layers.2.1,layers.2.2.1,
            fun V I =>
            Exists.elim (layers.2.2.2 V I) fun base data =>
            Exists.elim data fun z laws =>
            let known := laws.2.2 rank
            ⟨base,z,laws.1,laws.2.1,known.1,known.2.1,
              Exists.elim known.2.2 fun pts facts =>
              ⟨pts,facts.1,facts.2 real⟩⟩⟩⟩⟩⟩⟩

end
end Frontier.RudolphCounted
