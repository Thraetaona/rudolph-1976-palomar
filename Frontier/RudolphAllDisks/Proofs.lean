module

public import Frontier.RudolphAllDisks.Statements
public import Frontier.RudolphHeightBoundary.Proofs
public import Frontier.RudolphZeroSurgery.Proofs
public import Frontier.RudolphFilled.Proofs
public import Frontier.RudolphShiftHomology.Proofs
public import Frontier.RudolphFlat.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphAllDisks
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
  Frontier.RudolphHeightBoundary Frontier.RudolphTube Frontier.RudolphDiskGluing
  Frontier.RudolphZeroSurgery Frontier.RudolphZZNeat Frontier.RudolphFilled
  Frontier.RudolphShiftHomology Frontier.RudolphCircle
noncomputable section

theorem flat : Flat_Stmt := by
  intro b
  obtain ⟨r,hr,H,_⟩ := RudolphFlat.deform b
  exact RudolphCircle.transfer (RudolphFlat.normal b) r ⟨H⟩ hr _ (fun _ => rfl)

theorem disks : Disks_Stmt :=
  fun xs k d hs hd =>
  Exists.elim (RudolphZeroSurgery.surgery k d hd) fun u data =>
  Exists.elim data fun e data =>
  Exists.elim data fun r tube =>
  let n := tube.1
  let T := tube.2.2.1
  ⟨u,e,r,n,tube.2.1,T,fun a pos lt =>
    let surg := (tube.2.2.2 a pos lt).2.2
    let b := RudolphFilled.body xs k u hs n.1 e r T a pos lt
    let conn := b.2.2.2.1
    let fg := b.2.2.2.2.1
    ⟨surg.1,surg.2.1,surg.2.2.1,surg.2.2.2,b.1,b.2.1,b.2.2.1,conn,fg,
    Exists.elim (RudolphFilled.integral u e r T a pos lt) fun x axis =>
    ⟨x,axis.1,axis.2.1,fun s =>
      Exists.elim (axis.2.2 s) fun t step =>
      letI := fg x.val
      let v := t.map continuous_subtype_val
      ⟨t,step.1,step.2.1,step.2.2.1,step.2.2.2,
      Exists.elim (RudolphHeightBoundary.cover xs k u hs n.1 x.val axis.1.1 v
        (fun c => (step.2.1 c).1) step.2.2.2) fun deg data =>
      Exists.elim data fun Z data =>
      Exists.elim data fun m data =>
      let reg := data.1
      let bd := RudolphFilled.cyclic _ conn axis.1.2 v (fun c => (step.2.1 c).2) reg m.one
      let sh := RudolphShiftHomology.shift v step.2.2.2 deg m.one Z reg
      ⟨deg,Z,m,reg,b.2.2.2.2.2 reg,bd,data.2.1,sh.1,sh.2.1,sh.2.2,
      Exists.elim data.2.2 fun q data =>
      ⟨q,data.1,fun A hA f hf =>
        Exists.elim (data.2 A hA f hf) fun h data =>
        ⟨h,data.1,data.2.1,fun p S _pr two nz =>
          Exists.elim (data.2.2 p S two nz) fun D data =>
          Exists.elim data fun i data =>
          Exists.elim data fun j c =>
          ⟨D,i,j,c.1,c.2.1,c.2.2.1,c.2.2.2.1,
          Exists.elim c.2.2.2.2 fun U data =>
          Exists.elim data fun B data =>
          Exists.elim data fun H rest =>
          let _ := H.add
          let _ := H.top
          ⟨U,B,H,rest.1,b.2.2.2.2.2 H.reg,
            RudolphRim.ends _ _ H.reg (H.π (cls v)) ((H.over _).trans m.one) _,
            fun y hy z hz => sheets _ H.further _ bd z hz y hy,rest.2⟩⟩⟩⟩⟩⟩⟩⟩⟩

end
end Frontier.RudolphAllDisks
