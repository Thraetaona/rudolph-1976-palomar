module

public import Frontier.RudolphIntegrated.Statements
public import Frontier.RudolphAllDisks.Proofs
public import Frontier.RudolphReal.Proofs
public import Frontier.RudolphDeckModule.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphIntegrated
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
  Frontier.RudolphHeightBoundary Frontier.RudolphTube Frontier.RudolphDiskGluing
  Frontier.RudolphZeroSurgery Frontier.RudolphZZNeat Frontier.RudolphFilled
  Frontier.RudolphShiftHomology Frontier.RudolphCircle
noncomputable section

private theorem upgrade {d : Loop} {e a} {x : ↥(complement d)} {t : Path x x}
    [PathConnectedSpace ↥(complement d)] [AddGroup.FG (Travel x)] (ht : Integral t)
    (h : RudolphAllDisks.Conclusion d e a x t) : Analysis d e a x t :=
  Exists.elim h fun deg data =>
  Exists.elim data fun Z data =>
  Exists.elim data fun m data =>
  Exists.elim data fun reg c =>
    let s := c.2.2.2
    ⟨deg,Z,m,reg,c.1,c.2.1,c.2.2.1,s.1,s.2.1,s.2.2.1,
      RudolphDeckModule.deckModule t ht deg m.one Z reg,
      fun p _ => (RudolphPeriods.finite reg (cls t) m p).2,
      Exists.elim s.2.2.2 fun h₀ data =>
      ⟨h₀,data.1,fun A hA f hf =>
        Exists.elim (data.2 A hA f hf) fun h data =>
        ⟨h,data.1,data.2.1,fun p S _pr two nz =>
          Exists.elim (data.2.2 p S two nz) fun T data =>
          Exists.elim data fun i data =>
          Exists.elim data fun j data =>
          ⟨T,i,j,data.1,data.2.1,data.2.2.1,data.2.2.2.1,
          Exists.elim (RudolphPeriods.compare reg p) fun L facts =>
            ⟨L,facts.1,facts.2 t m.one T data.1⟩,
          Exists.elim data.2.2.2.2 fun U data =>
          Exists.elim data fun B data =>
          Exists.elim data fun H rest =>
          let _ := H.add
          let _ := H.top
          let ex := rest.2.2.2.2.2.2.1
          ⟨U,B,H,(RudolphRefined.refined m p T _ j U B H ex).2.2,
            (RudolphReal.real m p T _ j U B H ex).2,
            RudolphReal.pairing H.reg,rest⟩⟩⟩⟩⟩

theorem integrated : Integrated_Stmt :=
  fun xs k d hs hd =>
  Exists.elim (RudolphAllDisks.disks xs k d hs hd) fun u data =>
  Exists.elim data fun e data =>
  Exists.elim data fun r tube =>
  let _ := isPathConnected_iff_pathConnectedSpace.mp (RudolphSmooth.exterior k u tube.1.1).1
  ⟨u,e,r,tube.1,tube.2.1,tube.2.2.1,fun a pos lt =>
    let b := tube.2.2.2 a pos lt
    let c := b.2.2.2.2
    let fg := c.2.2.2.2.1
    ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,c.1,c.2.1,c.2.2.1,c.2.2.2.1,fg,
      Exists.elim c.2.2.2.2.2 fun x axis =>
      ⟨x,axis.1,axis.2.1,fun s =>
        Exists.elim (axis.2.2 s) fun t step =>
        let _ := fg x.val
        ⟨t,step.1,step.2.1,step.2.2.1,step.2.2.2.1,upgrade step.2.2.2.1 step.2.2.2.2⟩⟩⟩⟩

end
end Frontier.RudolphIntegrated
