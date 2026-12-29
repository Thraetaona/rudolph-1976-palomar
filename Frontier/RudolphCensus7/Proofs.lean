module

public import Frontier.RudolphCensus7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCensus7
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
private theorem opposite {n : ℕ} {v : Fin n → ℤ} {I : Type} {B : I → Prop} {C : ∀ l, B l → Prop}
    (cancel : (∀ l hl, C l hl) → ∀ i, v i = 0) : (∃ i, v i ≠ 0) → ∃ l hl, ¬ C l hl := by
  rintro ⟨i,hi⟩
  by_contra! all
  exact hi (cancel all i)

set_option maxHeartbeats 15500000 in
theorem census : Census7_Stmt := by
  intro n m' p prime kn idx pos' G v ζ rev d e a le x t deg Z m reg h F D rad tube ha lt both path based data J V stable calculus sp pol P rel E₀ I
  refine Exists.elim (data) ?_
  intro T rest0
  refine Exists.elim rest0 ?_
  intro r rest1
  refine Exists.elim rest1 ?_
  intro s info
  refine ⟨T,r,s,info.1,info.2.1,info.2.2.1,info.2.2.2.1,?_⟩
  refine Exists.elim (info.2.2.2.2) ?_
  intro U rest0
  refine Exists.elim rest0 ?_
  intro B rest1
  refine Exists.elim rest1 ?_
  intro H rest
  let _ := H.add
  let _ := H.top
  refine ⟨U,B,H,rest.1,rest.2.1,?_⟩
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
  refine Exists.elim (act.2.2.2.2.2 P rel E₀) ?_
  intro c rest0
  refine Exists.elim rest0 ?_
  intro q rest1
  refine Exists.elim rest1 ?_
  intro ω start
  let forms := start.2.2.2.2.2.2
  refine ⟨c,q,ω,start.1,start.2.1,start.2.2.1,start.2.2.2.1,start.2.2.2.2.1,start.2.2.2.2.2.1,
    forms.1,forms.2.1,forms.2.2.1,forms.2.2.2.1,?_⟩
  refine Exists.elim (forms.2.2.2.2) ?_
  intro L rest0
  refine Exists.elim rest0 ?_
  intro w rest1
  refine Exists.elim rest1 ?_
  intro u pair
  let layers := pair.2.2
  refine ⟨L,w,u,pair.1,pair.2.1,layers.1,layers.2.1,layers.2.2.1,?_⟩
  refine Exists.elim (layers.2.2.2 V I) ?_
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
  have witness := RudolphForm5.witness G.D c q ω f₀ start.2.2.1
  have transfer := RudolphLocal6.form tube ha lt path based m reg both.1 H D R i fin above moves L c start.1 (k := GaloisField p 2)
  have cov : IsCoveringMap i := RudolphOrbit5.pull (p := Z.proj) H.further (full d e a) h i above
  let _ := (RudolphThick5.slice tube ha lt reg both.1 D).1
  let cancel := facts.2.2.2
  let nd := fun l (hl : least B' W l) => Exists.elim (witness l hl) fun w someZ =>
      Exists.elim someZ fun z nz => transfer w z nz
  let motion := fun l => RudolphOnSheets.motion p (r+1) (B'.copies l) (H.π (cls t)) (j (z l)).val
  let extra (l) (hl : least B' W l) :=
    let ok := nd l hl
    let _ := ok.1
    let _ := ok.2.1
    let rep := facts.2.2.1 l hl
    let test := RudolphExamine6.test (P := pts l hl) (v := R.act (motion l)) (g := D.act (H.l (motion l)))
      calculus pos cov (moves (motion l)) ok.2.2.1 pair.1 ok.2.2.2 rep.1
      (rep.2 _ (stable.2.2.2 s div)).2
      (RudolphCohom6Actual.actual (W := LinearMap.range f₀) stable cov)
    have degree : H.l (motion l) = ↑(p^(2*(r+1)+1) * B'.copies l) :=
      RudolphReturn6.degree H.l ((H.over (cls t)).trans m.one) (j (z l)).property p r _
    have split : RudolphSplit6.Split (trim V) (D.act (H.l (motion l))) := by
      rw [degree]
      exact sp _
    have rot (k : ℕ) : RudolphReturn7J.Polar (trim V) ((D.act (H.l (motion l)))^[k]) := by
      rw [degree]
      have eq (u : ℕ) : (D.act (u : ℤ))^[k] = (D.act ↑(k*u) : Slice Z (full d e a) h → Slice Z (full d e a) h) := by
        funext x
        rw [RudolphStride.iterateAct,nsmul_eq_mul,Nat.cast_mul]
      rw [eq]
      exact pol _
    have real := RudolphRealize7.augment cov (moves (motion l)) split rot
      (fun D => (RudolphActual7.actual (W := LinearMap.range f₀) stable cov D).2)
      ok.2.2.1 pair.1 ok.2.2.2 (pair.2.1 (motion l)) test
    And.intro ok.2.2.2 (And.intro test (And.intro real (fun bad => RudolphFull6.missing test bad split)))
  exact ⟨pts,facts.1,facts.2.1,facts.2.2.1,extra,opposite cancel,cancel⟩

end
end Frontier.RudolphCensus7
