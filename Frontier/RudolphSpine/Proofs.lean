module

public import Frontier.RudolphSpine.Statements
public import Frontier.RudolphJoint.Proofs
public import Frontier.RudolphOnSheets.Proofs
public import Frontier.RudolphCableChain.Proofs
public import Frontier.RudolphCapPage.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

namespace Frontier.RudolphSpine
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




-- As in RudolphRefined, finite characters imply a finite center.
private theorem instances {D : Type} [AddGroup D] (p : ℕ) [Fact p.Prime]
    [Finite (D →+ ZMod p)] (T : values D p ≃ₗ[ZMod p] values D p) (M s : ℕ) :
    Finite (↥(values D p) × ↥(center T M s)) := by
  have : Finite ↥(values D p) := by infer_instance
  have : Finite (↥(values D p) →+ ZMod p) :=
    Finite.of_injective (fun f : values D p →+ ZMod p => ⇑f) DFunLike.coe_injective
  have : Finite ↥(center T M s) := by unfold center Form; infer_instance
  infer_instance

theorem refined {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (RudolphXPage.Ix G.D)}
    (sel : RudolphLagFinish.Selected G v p ζ rev)
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ}
    {le : full d e a ⊆ K d e a} {x : ↥(complement d)}
    [AddGroup.FG (Travel x)] {t : Path x x}
    {deg : Travel x →+ ℤ} {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ}
    {m : Meridian deg (cls t)} {reg : Regular deg Z} {h : Z.TotalSpace → ℝ}
    {F : Motion ↥(full d e a)} {φ : C(↥(full d e a),Circle)}
    {D : Return F Z h (AddMonoidHom.id ℤ) 1 x}
    {radius : ℝ} (tube : Tube d e radius) (ha : 0 < a) (lt : a < radius)
    (double : Both Z (AddMonoidHom.id ℤ) h)
    (based : Based t φ F) (read : Reads x φ Z h)
    (tot : RudolphMeasured.Total (GaloisField p 2) le D)
    (data : Layers le t Z m reg h p G.S) : Refined G v ζ rev le t Z m reg h D :=
  Exists.elim data fun T data =>
  Exists.elim data fun r data =>
  Exists.elim data fun s info =>
  ⟨T,r,s,info.1,info.2.1,info.2.2.1,info.2.2.2.1,info.2.2.2.2.1,
    Exists.elim info.2.2.2.2.2 fun U data =>
    Exists.elim data fun B data =>
    Exists.elim data fun H rest =>
    let _ := H.add
    let _ := H.top
    let _ : Finite (deg.ker →+ ZMod p) := RudolphApply.finite deg (cls t) m
    let _ := instances p T (p^(2*r+1)) s
    let _ : Finite ↥(values deg.ker p) := by infer_instance
    let _ : Finite ↥(center T (p^(2*r+1)) s) :=
      Finite.of_injective (fun c => ((0 : values deg.ker p),c)) (fun _ _ e => congrArg Prod.snd e)
    let tail := rest.2.2.2
    ⟨U,B,H,rest.1,rest.2.1,
      Exists.elim (rest.2.2.1 φ F based read D) fun R data =>
      Exists.elim data fun i cover =>
      let full := rest.2.1.2 _ tail.2.2.2.1 R
      let _ : Finite H.l.ker := Finite.of_equiv _ H.e.symm
      let principal := RudolphTogether.together reg H.reg H.further
        (fun y => ⟨((H.sheets y).symm (0,0)).val,((H.sheets y).symm (0,0)).property⟩)
        double le ((RudolphThree.exterior tube).2 a ha lt) D R i cover.1 cover.2.1
        cover.2.2.2.1 cover.2.2.2.2.1
      let more := tail.2.2.2.2.2.2.2
      ⟨R,i,full,⟨inferInstance,by
        refine ⟨principal,?_⟩
        intro P rel E
        refine Exists.elim (RudolphHandleCups.cycle P rel) ?_
        intro c ce
        have hc := ce.1
        have ev : RudolphHandleCups.Evaluates P c := ce.2
        refine Exists.elim (RudolphHandleSpectrum.identify sel E ev) ?_
        intro q qe
        refine Exists.elim (tot.2.2.2 c hc) ?_
        intro ω oe
        have rd := oe.1
        have eval := oe.2.2.2
        have readers := qe.2.2.2 ω rd
        have conj := qe.1
        have diag := qe.2.1
        have nd := readers.1
        have split := readers.2.1
        have weight := readers.2.2
        refine ⟨c,q,ω,hc,ev,rd,conj,diag,qe.2.2.1,nd,split,weight,?_⟩
        intro keep
        let L := Classical.choice (RudolphLiftSum.lifts principal.1)
        have y := principal.2 L c hc keep
        refine Exists.elim y.2.2 ?_
        intro w wr
        refine Exists.elim wr ?_
        intro u both
        refine ⟨L,w,u,y.1,y.2.1,both.1,both.2,(eval w both.1).1,?_⟩
        intro base S
        refine Exists.elim (RudolphSeamExact.holonomy sel tube ha lt m reg le D
          base S T r s info.1 info.2.2.1 H more.1 more.2.2.2.2.2.2 c keep q ω rd diag weight) ?_
        intro z zh
        refine ⟨z,zh.1,zh.2.1,zh.2.2.1,zh.2.2.2,?_⟩
        intro boundary
        have ch := RudolphNodeData.touch double.1.1 E ev boundary
        refine Exists.elim (RudolphAlternative.orientation le D tot c hc 1 keep w both.1 ch) ?_
        intro ω' ori
        have o := ori.choose_spec
        have lag := o.2.2.2.2.2
        rw [RudolphPassage.unique o.1 rd] at lag
        refine ⟨lag,RudolphSeamLines.actual sel le D tot c keep q ω rd conj diag nd split lag zh.2.1,?_⟩
        intro real cuts
        refine Exists.elim (RudolphAlternative.count G v p ζ rev sel le D tot c hc keep w both.1 ch) ?_
        intro ω'' count
        have go := count.2
        rw [RudolphPassage.unique count.1 rd] at go
        exact (go q conj diag nd split
          (fun l hl => RudolphNodeData.node info.2.1 info.2.2.1 full y.1 y.2.1 both.2 real (cuts l hl))).2.2⟩,
        RudolphOnSheets.sheets G v p ζ rev sel le D R T
        (fun c => H.e.symm (0,c)) s r info.2.1 info.2.2.1 tot full,cover⟩,tail⟩⟩

theorem cap {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (RudolphXPage.Ix G.D)}
    (sel : RudolphLagFinish.Selected G v p ζ rev) : Cap G v ζ rev :=
  @fun _d _e _r _a tube pos lt _le _x _ t st _s eq _Q valid =>
  Exists.elim (RudolphCapPage.cap tube pos lt valid) fun Φ data =>
  Exists.elim data fun M data =>
  let based := data.2.1 t eq
  let adv := data.1
  Exists.elim data.2.2 fun P ext =>
  ⟨⟨Φ,M,data.1⟩,fun y => ⟨P (Quot.mk _ (.inl y)),ext.1 y⟩,based,
    ⟨P,ext.1,ext.2.1,ext.2.2,
      Exists.elim st fun deg data =>
      Exists.elim data fun Z data =>
      Exists.elim data fun m data =>
      Exists.elim data fun reg rest =>
      let rank := rest.2.2.2.2.2.2.2.2
      let q := rank.2.2.1
      ⟨deg,Z,m,reg,q,
        Exists.elim (rank.2.2.2.2.2 Φ M based) fun h data =>
        let D := Classical.choice data.2.2.2.1
        let tot := q.2 h data.1 D
        let J := data.2.2.1.choose
        let eqJ := data.2.2.1.choose_spec
        ⟨h,data.1,data.2.1,data.2.2.1,D,
          RudolphSqueeze.slice_hold tube pos lt valid P ext.1 ext.2.2 D J eqJ,
          fun history => RudolphBookCyclic.cyclic G (D := ⟨Φ,M,adv⟩) history J eqJ D,
          tot,refined sel tube pos lt data.1 based data.2.1 tot data.2.2.2.2⟩⟩⟩⟩

theorem spine : Spine_Stmt :=
  @fun _ _ _ _ _ _ _ _ _ _ _ sel => cap sel

end
end Frontier.RudolphSpine
