module

public import Frontier.RudolphJoint.Statements
public import Frontier.RudolphFlowDisk.Proofs
public import Frontier.RudolphMeasured.Proofs
public import Frontier.RudolphLagFinish.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphJoint
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
  Frontier.RudolphHeightBoundary Frontier.RudolphTube Frontier.RudolphDiskGluing
  Frontier.RudolphZeroSurgery Frontier.RudolphZZNeat Frontier.RudolphFilled
  Frontier.RudolphShiftHomology Frontier.RudolphCircle Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphMonodromy Frontier.RudolphPageTower Frontier.RudolphMeridianLog
noncomputable section


-- Reuse the finite-center argument of RudolphRefined and the reading
-- of a prescribed lift in RudolphFlowDisk.
private theorem instances {D : Type} [AddGroup D] (p : ℕ) [Fact p.Prime]
    [Finite (D →+ ZMod p)] (T : values D p ≃ₗ[ZMod p] values D p) (M s : ℕ) :
    Finite (↥(values D p) × ↥(center T M s)) := by
  have : Finite ↥(values D p) := by infer_instance
  have : Finite (↥(values D p) →+ ZMod p) :=
    Finite.of_injective (fun f : values D p →+ ZMod p => ⇑f) DFunLike.coe_injective
  have : Finite ↥(center T M s) := by unfold center Form; infer_instance
  infer_instance

private theorem clockRead {X : Type} [TopologicalSpace X] {A : Set X} {x : X}
    {φ : C(↥A,Circle)} {Z : FiberBundleCore X X ℤ} {g h : Z.TotalSpace → ℝ}
    (hx : x ∈ A) (r : Reads x φ Z g) (eq : Set.EqOn (-h) (-g) (Z.proj ⁻¹' A)) :
    Reads x φ Z h := by
  have agree (y) (hy : Z.proj y ∈ A) : h y = g y := neg_injective (eq hy)
  exact ⟨(agree _ hx).trans r.1,fun y hy => (congrArg cis (agree y hy)).trans (r.2 y hy)⟩

theorem study {xs : List Loop} {k d : Loop} (hs : HasSum xs k) (hd : Disk k d)
    {e : OpenPartialHomeomorph E E} {r a : ℝ} (tube : Tube d e r) (pos : 0 < a) (lt : a < r)
    {x : ↥(complement d)} {t : Path x x} [AddGroup.FG (Travel x)]
    (hx : x ∈ RudolphFullRank.old d e a) (old : ∀ u, t u ∈ RudolphFullRank.old d e a)
    (int : Integral t) (ha : IsCompact (full d e a)) (le : full d e a ⊆ K d e a)
    (ht : ∀ u, t u ∈ full d e a) (test : Tests (full d e a) t ht)
    (data : RudolphIntegrated.Analysis d e a x t)
    (p S : ℕ) [Fact p.Prime] (two : (2 : ZMod p) ≠ 0) (nz : (S : ZMod p) ≠ 0) :
    Study le t p S :=
  Exists.elim data fun deg data =>
  Exists.elim data fun Z data =>
  Exists.elim data fun m data =>
  Exists.elim data fun reg d₀ =>
  let i₀ := d₀.2.2.2.2
  let rank := RudolphCoverRank.rank xs k d hs hd tube pos lt hx t old int reg m.one
  ⟨deg,Z,m,reg,d₀.1,d₀.2.1,d₀.2.2.1,d₀.2.2.2.1,
    i₀.1,i₀.2.1,i₀.2.2.1,i₀.2.2.2.1,rank.1,
    RudolphMeasured.measure _ reg le _ (rank.2.1 p),
    RudolphMeasured.galois p tube pos lt le reg (rank.1 _) (rank.2.1 p),
    RudolphMeasured.measure _ reg le _ rank.2.2.1,
    Exists.elim i₀.2.2.2.2 fun _ a₀ =>
    let make : ∀ A, IsClosed A → ∀ f, Prescribed Z A f →
        ∃ h, Both Z (AddMonoidHom.id ℤ) h ∧ Set.EqOn (-h) f (Z.proj ⁻¹' A) ∧
          Layers le t Z m reg h p S :=
      fun A hc f hf =>
      Exists.elim (a₀.2 A hc f hf) fun h result =>
      ⟨h,result.1,result.2.1,
      Exists.elim (result.2.2 p S two nz) fun T data =>
      Exists.elim data fun i data =>
      Exists.elim data fun s data =>
      ⟨T,i,s,data.1,data.2.1,data.2.2.1,data.2.2.2.1,data.2.2.2.2.1,
      Exists.elim data.2.2.2.2.2 fun U data =>
      Exists.elim data fun B data =>
      Exists.elim data fun H rest =>
      let _ := H.add
      let _ := H.top
      let _ : Finite (deg.ker →+ ZMod p) := RudolphApply.finite deg (cls t) m
      let _ := instances p T (p^(2*i+1)) s
      let _ : Finite H.l.ker := Finite.of_equiv _ H.e.symm
      let exp := rest.2.2.2.2.2.2.2.2.2.1
      let fin := rank.2.2.2 H.reg H.l ((H.over _).trans m.one) H.further p exp
      ⟨U,B,H,RudolphMeasured.measure _ H.reg le H.l fin.1,
        RudolphMeasured.measure _ H.reg le H.l fin.2,
        fun _φ _F b rd D => compatible ha b reg m.one rd D H rest.2.2.2.1,rest⟩⟩⟩
    ⟨Exists.elim (make ∅ isClosed_empty (fun _ => 0)
       ⟨continuous_const.continuousOn,fun _ _ e => e.elim⟩) fun h r' => ⟨h,r'.1,r'.2.2⟩,
    fun φ _F b =>
    Exists.elim (RudolphPhase.clock _ ha.isClosed t ht test φ (negative b ht) reg m.one)
      fun _g pre =>
    Exists.elim (make _ ha.isClosed _ pre.2.1) fun h result =>
    let hread := clockRead (show x ∈ full d e a from t.source ▸ ht 0) pre.2.2 result.2.1
    let ret := returns ha b reg (AddMonoidHom.id ℤ) m.one h result.1 hread.1 hread.2
    ⟨h,result.1,hread,(RudolphPhase.project ha φ reg h result.1 hread).2,
      m.one ▸ ret,result.2.2⟩⟩⟩

theorem exterior : Exterior_Stmt :=
  fun xs k d hs hd p S _ two nz =>
  Exists.elim (RudolphIntegrated.integrated xs k d hs hd) fun u data =>
  Exists.elim data fun e data =>
  Exists.elim data fun r tube =>
  ⟨u,e,r,tube.1,tube.2.1,tube.2.2.1,fun a pos lt =>
    let b := tube.2.2.2 a pos lt
    let c := b.2.2.2.2
    ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.1,
    Exists.elim c.2.2.2.2.2 fun x axis =>
    let _ := c.2.2.2.2.1 x.val
    ⟨x,axis.1,axis.2.1,fun s =>
      Exists.elim (axis.2.2 s) fun t step =>
      let log := RudolphMeridianLog.test xs k u hs tube.1.1 e r tube.2.2.1 a pos lt x.val
        (t.map continuous_subtype_val) step.2.2.2.1 step.2.1
      ⟨t,step.1,step.2.1,step.2.2.1,step.2.2.2.1,log,
        study hs tube.1.1 tube.2.2.1 pos lt (x := x.val) (t := t.map continuous_subtype_val)
          ⟨axis.1.1,x.property.2⟩ (fun i => ⟨(step.2.1 i).1,(t i).property.2⟩)
          step.2.2.2.1 c.2.1 c.2.2.1 (fun i => (step.2.1 i).2) log step.2.2.2.2 p S two nz⟩⟩⟩⟩

theorem joint : Joint_Stmt :=
  @fun _ K a alg nontriv distinct _ idx pos counts k d hs hd =>
  Exists.elim (RudolphLagFinish.select K a idx pos alg nontriv distinct counts) fun G data =>
  Exists.elim data fun p data =>
  Exists.elim data fun prime data =>
  let _ := prime
  Exists.elim data fun z data =>
  Exists.elim data fun rev sel =>
  ⟨G,p,prime,z,rev,sel,exterior _ k d hs hd p G.S sel.2.2.1 sel.2.2.2.1⟩

end
end Frontier.RudolphJoint
