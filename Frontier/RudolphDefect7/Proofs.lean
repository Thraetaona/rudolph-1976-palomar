module

public import Frontier.RudolphDefect7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDefect7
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

open Frontier.RudolphFusion Frontier.RudolphCounted
  Frontier.RudolphCaps5Actual Frontier.RudolphCaps5Mount Frontier.RudolphMarked5
attribute [local instance] quotientFinite

set_option maxHeartbeats 15500000 in
theorem defect : Defect_Stmt := by
  intro n m' p prime kn idx pos' G v ζ rev d e a le x t deg Z m reg h F D P E₀ V I di ct sel data
  unfold Defect7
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
  let _ := fin
  let real := act.2.2.2.2.1
  let above := act.2.1
  let moves := act.2.2.1
  let div := info.2.1
  let nz := info.2.2.1
  let pos : 0 < s := Nat.pos_of_ne_zero (fun h0 => nz (h0 ▸ Nat.cast_zero))
  let j := fun c : center T (p^(2*r+1)) s => H.e.symm (0,c)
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
  let B' := marked G.D (LinearMap.range
    (q.toLinearMap.comp (restriction (GaloisField p 2) le D.lines 0)))
  let f₀ := q.toLinearMap.comp (restriction (GaloisField p 2) le D.lines 0)
  let W := cups B' (LinearMap.BilinForm.congr q ω) f₀
  let _ : Finite (↥(values deg.ker p) × ↥(center T (p^(2*r+1)) s)) := Finite.of_equiv _ H.e
  let fE : Finite ↥(values deg.ker p) :=
    Finite.of_injective (fun a => (a,(0 : center T (p^(2*r+1)) s))) (fun _ _ e => congrArg Prod.fst e)
  let fC : Finite ↥(center T (p^(2*r+1)) s) :=
    Finite.of_injective (fun c => ((0 : values deg.ker p),c)) (fun _ _ e => congrArg Prod.snd e)
  let _ := fE
  let _ := fC
  let tests := facts.2.2.2.1
  have num : RudolphZRoots.Numeric B' G.S := G.label.numeric B'.block
  have cab := (RudolphZRoots.roots B' G.S G.nz num p sel.2.1 ζ sel.2.2.2.2.1).1
  have cop : p.Coprime s :=
    prime.out.coprime_iff_not_dvd.mpr (fun h => nz ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have chosen := RudolphDirection7.select sel le D di ct reg c forms.2.2.2.1 q ω start.2.2.1
    start.2.2.2.1 start.2.2.2.2.1 forms.1 forms.2.1 known.1
  have force (l) (hl : least B' W l) (same : RudolphDirection7.Same B' W l) :=
    RudolphDirection7.sign num cab same sel.1 sel.2.1 div cop nz (pts l hl)
  refine ⟨pts,facts.1,?_⟩
  intro rims motion
  refine ⟨facts.2.1,facts.2.2.1,?_⟩
  intro down
  refine ⟨tests,fun l hl =>
    RudolphStationary7.resolve pos (tests l hl).2.2.1,fE,fC,?_,?_,facts.2.2.2.2.2⟩
  · intro live
    refine Exists.elim (chosen live) ?_
    intro l ok
    let hl := ok.1
    let same := ok.2
    have sg := force l hl same
    have deny : ¬ Compare i rims (motion l) y (pts l hl) := by
      intro cmp
      have atlas := RudolphMarked5.close (T := T) (j := j) (R := R) (s := s) (r := r+1)
        (z := z l) (P := pts l hl) (le := le) (facts.2.2.1 l hl).1 cmp
      have ret := RudolphAtlas4.useAtlas (T := T) (j := j) (r := r+1) (z := z l)
        div nz act.1 pair.1 pair.2.1 layers.2.1 real (pts l hl) atlas
      apply RudolphFinish.exclude B' W l p G.S ret
      intro k A Q _ _ _ _ _ _ _ s' r' T' P' nz' div' cop' X B Y H _ _ _ _ _ _ _ _ _ _ b J U nd comp cut
      rw [RudolphXHodge.signed_cut b J U nd comp cut]
      have sig := RudolphDirection7.sign num cab same sel.1 sel.2.1 div' cop' nz' P'
      exact fun eq => by rw [← eq] at sig; unfold RudolphDirection7.directed at sig; split at sig <;> exact lt_irrefl _ sig
    exact ⟨l,hl,same,sg,RudolphLocus7.focus sg,deny,(tests l hl).2.2.2 deny⟩
  intro zero j
  by_contra ne
  refine Exists.elim (chosen ⟨j,ne⟩) ?_
  intro l ok
  let hl := ok.1
  let same := ok.2
  have sg := force l hl same
  rw [zero l hl] at sg
  unfold RudolphDirection7.directed at sg
  split at sg <;> exact lt_irrefl _ sg

end
end Frontier.RudolphDefect7
