module

public import Frontier.RudolphFlowDisk.Statements
public import Frontier.RudolphIntegrated.Proofs
public import Frontier.RudolphPageTower.Proofs
public import Frontier.RudolphMeridianLog.Proofs
public import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFlowDisk
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
  Frontier.RudolphHeightBoundary Frontier.RudolphTube Frontier.RudolphDiskGluing
  Frontier.RudolphZeroSurgery Frontier.RudolphZZNeat Frontier.RudolphFilled
  Frontier.RudolphShiftHomology Frontier.RudolphCircle Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphMonodromy Frontier.RudolphPageTower Frontier.RudolphMeridianLog
noncomputable section

private theorem clockRead {X : Type} [TopologicalSpace X] {A : Set X} {x : X}
    {φ : C(↥A,Circle)} {Z : FiberBundleCore X X ℤ} {g h : Z.TotalSpace → ℝ}
    (hx : x ∈ A) (r : Reads x φ Z g) (eq : Set.EqOn (-h) (-g) (Z.proj ⁻¹' A)) :
    Reads x φ Z h := by
  have agree (y) (hy : Z.proj y ∈ A) : h y = g y := neg_injective (eq hy)
  exact ⟨(agree _ hx).trans r.1,fun y hy => (congrArg cis (agree y hy)).trans (r.2 y hy)⟩

theorem upgrade {d : Loop} {e a} {x : ↥(complement d)} {t : Path x x}
    (ha : IsCompact (full d e a)) (ht : ∀ u, t u ∈ full d e a)
    (test : Tests (full d e a) t ht) (data : RudolphIntegrated.Analysis d e a x t) :
    FlowAnalysis d e a x t :=
  Exists.elim data fun deg data =>
  Exists.elim data fun Z data =>
  Exists.elim data fun m data =>
  Exists.elim data fun reg d₀ =>
  let i₀ := d₀.2.2.2.2
  ⟨deg,Z,m,reg,d₀.1,d₀.2.1,d₀.2.2.1,d₀.2.2.2.1,
    i₀.1,i₀.2.1,i₀.2.2.1,i₀.2.2.2.1,
    Exists.elim i₀.2.2.2.2 fun h₀ a₀ =>
    ⟨h₀,a₀.1,fun φ F b =>
    Exists.elim (RudolphPhase.clock _ ha.isClosed t ht test φ (negative b ht) reg m.one)
      fun _g pre =>
    Exists.elim (a₀.2 _ ha.isClosed _ pre.2.1) fun h result =>
    let hread := clockRead (show x ∈ full d e a from t.source ▸ ht 0) pre.2.2 result.2.1
    let ret := returns ha b reg (AddMonoidHom.id ℤ) m.one h result.1 hread.1 hread.2
    let D : Return F Z h (AddMonoidHom.id ℤ) 1 x :=
      Classical.choice (show Nonempty (Return F Z h (AddMonoidHom.id ℤ) 1 x) from
        m.one ▸ ret)
    ⟨h,result.1,hread,(RudolphPhase.project ha φ reg h result.1 hread).2,D,
    fun p S _pr two nz =>
    Exists.elim (result.2.2 p S two nz) fun T data =>
    Exists.elim data fun i data =>
    Exists.elim data fun s data =>
    ⟨T,i,s,data.1,data.2.1,data.2.2.1,data.2.2.2.1,data.2.2.2.2.1,
    Exists.elim data.2.2.2.2.2 fun U data =>
    Exists.elim data fun B data =>
    Exists.elim data fun H rest =>
    let _ := H.add
    let _ := H.top
    ⟨U,B,H,compatible ha b reg m.one hread D H rest.2.2.2.1,rest⟩⟩⟩⟩⟩

theorem flow : Flow_Stmt :=
  fun xs k d hs hd =>
  Exists.elim (RudolphIntegrated.integrated xs k d hs hd) fun u data =>
  Exists.elim data fun e data =>
  Exists.elim data fun r tube =>
  ⟨u,e,r,tube.1,tube.2.1,tube.2.2.1,fun a pos lt =>
    let b := tube.2.2.2 a pos lt
    let c := b.2.2.2.2
    ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.1,
    Exists.elim c.2.2.2.2.2 fun x axis =>
    ⟨x,axis.1,axis.2.1,fun s =>
      Exists.elim (axis.2.2 s) fun t step =>
      let log := RudolphMeridianLog.test xs k u hs tube.1.1 e r tube.2.2.1 a pos lt x.val
        (t.map continuous_subtype_val) step.2.2.2.1 step.2.1
      ⟨t,step.1,step.2.1,step.2.2.1,step.2.2.2.1,log,
        upgrade c.2.1 (fun u => (step.2.1 u).2) log step.2.2.2.2⟩⟩⟩⟩

end
end Frontier.RudolphFlowDisk
