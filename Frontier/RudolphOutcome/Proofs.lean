module

public import Frontier.RudolphOutcome.Statements
public import Frontier.RudolphSpine.Proofs
public import Frontier.RudolphOrientedLink.Proofs
public import Frontier.RudolphSeamCriteria.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphOutcome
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

theorem transport {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (RudolphXPage.Ix G.D)}
    (c : Cap G v ζ rev) {ρ : ℝ} {W : Fin m → Chart} {A : ∀ k, RudolphBookGlue.Book (Piece W k)}
    (source : Sources G ρ W A) : FromLayout G v ζ rev W A :=
  @fun _ _ _ _ tube ha lt le _ _ t st s eq _ _ _ _ _ layout =>
  Exists.elim (RudolphBookActual.actual source layout) fun Q good =>
  Exists.elim (c tube ha lt le t st s eq Q good.2.1) fun B d =>
  let hist := good.2.2.2 B d.1
  ⟨Q,B,good.1,good.2.1,d.1,hist,d.2.1,
    Exists.elim d.2.2 fun _ ext =>
    Exists.elim ext.2.2.2 fun deg more =>
    Exists.elim more fun Z more =>
    Exists.elim more fun mer more =>
    Exists.elim more fun reg more =>
    Exists.elim more.2 fun h facts =>
    Exists.elim facts.2.2.2 fun D act =>
    ⟨deg,Z,mer,reg,h,facts.1,facts.2.1,D,act.1,
      fun l =>
        let C := Classical.choice (act.2.1 hist l)
        ⟨C,fun P =>
          let _ := reg.connected
          ⟨⟨PathConnectedSpace.somePath _ _⟩,fun r => RudolphBookLoops.seams C r P⟩⟩,
      act.2.2⟩⟩

theorem outcome : Outcome_Stmt :=
  @fun _ K a alg nt di _ idx pos ct k d hs hd =>
  ⟨RudolphOrientedLink.compare.2,
  Exists.elim (joint K a alg nt di idx pos ct k d hs hd) fun G data =>
  Exists.elim data fun p data =>
  Exists.elim data fun prime data =>
  let _ := prime
  Exists.elim data fun ζ data =>
  Exists.elim data fun rev info =>
  let c : Cap G a ζ rev := RudolphSpine.cap info.1
  let rows := Filter.eventually_all.mpr (fun i => RudolphCableChain.chain _ (G.rep i))
  let image := RudolphImageScope.same (fun i => (alg i).1) G
  ⟨G,p,prime,ζ,rev,info.1,info.2,c,
    ((rows.and image).and (RudolphBookActual.sources G)).mono fun _ together =>
      ⟨together.1.1,(together.1.2.2 k).mp hs,
        Exists.elim together.2 fun W data =>
        Exists.elim data fun A result => ⟨W,A,result,transport c result⟩⟩⟩⟩

end
end Frontier.RudolphOutcome
