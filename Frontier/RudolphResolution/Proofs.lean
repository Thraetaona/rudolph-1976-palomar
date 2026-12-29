module

public import Frontier.RudolphResolution.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphResolution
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

set_option maxHeartbeats 3000000 in
theorem upgrade {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (Ix G.D)} (sel : Selected G v p ζ rev)
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ}
    {le : full d e a ⊆ K d e a} {x : ↥(complement d)} {t : Path x x}
    [AddGroup.FG (Travel x)] {deg : Travel x →+ ℤ}
    {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ}
    {m : Meridian deg (cls t)} {reg : Regular deg Z} {h : Z.TotalSpace → ℝ}
    {F : RudolphBookGlue.Book ↥(full d e a)} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (cont : Continuous h) (tot : RudolphMeasured.Total (GaloisField p 2) le D)
    (data : Refined G v ζ rev le t Z m reg h D) : Raised (F := F) G v ζ rev le t Z m reg h D :=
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
      ⟨R,i,fin,output.1,above,moves,offer,
        fun l V => RudolphRings.rims (r := r) (s := s) H m.one up info.2.2.2.1 kill D R i
          tors above moves num div V,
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
          refine ⟨c,q,ω,hc,ev,rd,conj,diag,start.2.2.2.2.2.1,forms.1,forms.2.1,forms.2.2.1,?_⟩
          intro keep
          refine Exists.elim (forms.2.2.2 keep) ?_
          intro L data
          refine Exists.elim data ?_
          intro w data
          refine Exists.elim data ?_
          intro u pair
          have layers := pair.2.2
          refine ⟨L,w,u,pair.1,pair.2.1,layers.1,layers.2.1,layers.2.2.1,?_⟩
          intro base S
          refine Exists.elim (layers.2.2.2 base S) ?_
          intro z measured
          refine ⟨z,measured.1,measured.2.1,measured.2.2.1,measured.2.2.2.1,?_⟩
          intro touch
          have proved := measured.2.2.2.2 touch
          have cl := proved.2.1
          refine ⟨proved.1,cl,?_,?_,?_⟩
          · intro l c
            exact RudolphSeamLift.order H reg i tors.cover above base ((S l).loop c) (z l)
              (cl.nonzero l) ((measured.1 l).2.2 c) (measured.1 l).2.1
          · exact RudolphSeamCriteria.criteria cl sel.1
              (fun j => (RudolphSeamExact.units num sel.2.2.2.1 j).2) s (r+1) nz
          intro real cuts
          have ch := RudolphNodeData.touch cont E ev touch
          refine Exists.elim (RudolphAlternative.count G v p ζ rev sel le D tot c hc keep w layers.1 ch) ?_
          intro ω' result
          have go := result.2
          rw [RudolphPassage.unique result.1 rd] at go
          exact (go q conj diag forms.1 forms.2.1
            (fun l hl => RudolphNodeData.node div nz output.1 pair.1 pair.2.1 layers.2.1 real (cuts l hl))).2.2⟩⟩⟩

theorem mount {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (Ix G.D)} (sel : Selected G v p ζ rev)
    {W : Fin m → Chart} {A : ∀ k, RudolphBookGlue.Book (Piece W k)}
    (h : FromLayout G v ζ rev W A) : Mounted G v ζ rev W A :=
  @fun _ _ _ _ tube ha lt le _ _ t st s eq _ _ _ _ _ layout =>
  Exists.elim (h tube ha lt le t st s eq layout) fun Q data =>
  Exists.elim data fun B b =>
  ⟨Q,B,b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,
    Exists.elim b.2.2.2.2.2 fun deg data =>
    Exists.elim data fun Z data =>
    Exists.elim data fun m data =>
    Exists.elim data fun reg data =>
    Exists.elim data fun height facts =>
    Exists.elim facts.2.2 fun D act =>
    ⟨deg,Z,m,reg,height,facts.1,facts.2.1,D,act.1,act.2.1,act.2.2.1,
      upgrade (F := B) sel facts.1.1.1 act.2.2.1 act.2.2.2⟩⟩

theorem resolution : Resolution_Stmt :=
  @fun _ K a alg nt di _ idx pos ct k d hs hd =>
  let result := RudolphOutcome.outcome K a alg nt di idx pos ct k d hs hd
  ⟨result.1,
    Exists.elim result.2 fun G data =>
    Exists.elim data fun p data =>
    Exists.elim data fun prime data =>
    let _ := prime
    Exists.elim data fun ζ data =>
    Exists.elim data fun rev facts =>
    ⟨G,p,prime,ζ,rev,facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.mono fun _ h =>
      ⟨h.1,h.2.1,Exists.elim h.2.2 fun W data =>
        Exists.elim data fun A use => ⟨W,A,use.1,mount facts.1 use.2⟩⟩⟩⟩

end
end Frontier.RudolphResolution
