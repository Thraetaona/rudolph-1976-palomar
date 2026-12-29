module

public import Frontier.RudolphSeamReturn.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamReturn
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace
  Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight
  Frontier.RudolphSeamAffine Frontier.RudolphTransport Frontier.RudolphSeamLift
  Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets
variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G] {x : X}
  {Z : FiberBundleCore X X ℤ} {W : FiberBundleCore X X G} {ρ : Travel x →+ G}
  {A : Set X} {h : Z.TotalSpace → ℝ} {k : W.TotalSpace → ℝ}
  {F : Motion ↥A} {l : G →+ ℤ} {u : G}

theorem pureDeck (R : Return F W k l u x) (w : G) (hw : l w = 0) (b : Slice W A k) :
    (R.act w b).val = deck W w b.val := by
  have e := R.split w b 0
  simp only [R.lines.line,R.lines.up.start,hw,Int.cast_zero,sub_zero] at e
  exact e.symm

private theorem fixes (R : Return F W k l u x) (a : Slice W A k) : R.act 0 a = a := by
  apply (R.act 0).injective
  rw [← R.mul,zero_add]

private theorem faithful (R : Return F W k l u x) (b : Slice W A k)
    {a c : G} (ha : l a = 0) (hc : l c = 0)
    (eq : R.act a b = R.act c b) : a = c := by
  have h := congrArg Subtype.val eq
  rw [pureDeck R a ha,pureDeck R c hc] at h
  exact add_right_cancel (congrArg (fun w : W.TotalSpace => (w.snd : G)) h)

private theorem frame (cov : Regular ρ W) (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    (R : Return F W k l u x) (i : C(Slice W A k,Slice Z A h))
    (above : ∀ b, (i b).val = forget Z W l b.val)
    (moves : ∀ g y, i (R.act g y) = D.act (l g) (i y))
    (y : Slice Z A h) (b : ↥(i ⁻¹' {y})) :
    ∃ e : l.ker ≃ ↥(i ⁻¹' {y}), ∀ w, (e w).val = R.act w.val b.val := by
  have ib : i b.val = y := b.property
  let f : l.ker → ↥(i ⁻¹' {y}) := fun w =>
    ⟨R.act w.val b.val,show i _ = y by rw [moves,w.property,fixes,ib]⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,fun _ => rfl⟩
  · intro a c eq
    exact Subtype.ext (faithful R b.val a.property c.property (congrArg Subtype.val eq))
  · intro c
    have ic : i c.val = y := c.property
    have same := (above b.val).symm.trans ((congrArg Subtype.val (ib.trans ic.symm)).trans
      (above c.val))
    obtain ⟨w,hw,_⟩ := cov.principal b.val.val c.val.val
      (congrArg (fun v : Z.TotalSpace => v.proj) same)
    have e := congrArg (fun v : Z.TotalSpace => (v.snd : ℤ)) same
    have zero : l w = 0 := by
      let v : G := b.val.val.snd
      rw [←hw] at e
      change l v = l (w + v) at e
      rw [map_add] at e
      exact add_eq_right.mp e.symm
    exact ⟨⟨w,zero⟩,Subtype.ext (Subtype.ext ((pureDeck R _ zero _).trans hw))⟩

set_option maxHeartbeats 900000 in
theorem returning : Return_Stmt := by
  intro p s r d _ X E C _ _ _ _ _ x Z deg t T U α B H _ _ M one up tp A h k F
    D R i cover above moves z g y a S b
  obtain ⟨e,frameEq⟩ := frame H.reg D R i above moves y b
  have base : e 0 = b := Subtype.ext ((frameEq 0).trans (fixes R b.val))
  have run (c : S) : ∃ d : S, ∃ q : Path (R.act g c.val) d.val, ∀ t, i (q t) = a t := by
    have hc : i c.val = y := c.property
    have start : a.toContinuousMap 0 = i (R.act g c.val) := by
      rw [moves,hc]
      exact a.source
    let v := cover.liftPath a.toContinuousMap _ start
    have pr (t) : i (v t) = a t := congrFun (cover.liftPath_lifts _ _ start) t
    exact ⟨⟨v 1,(pr 1).trans a.target⟩,⟨v,cover.liftPath_zero _ _ start,rfl⟩,pr⟩
  choose step q hq using run
  have coord (w : H.l.ker) : (e w).val.val = deck H.W w.val b.val.val :=
    (congrArg Subtype.val (frameEq w)).trans (pureDeck R _ w.property _)
  refine ⟨e,step,base,coord,fun c => ⟨q c,hq c⟩,?_⟩
  rintro ⟨j,hj⟩ Q
  let v := -g + (e.symm (step b)).val
  have dim : H.l (g + v) = 0 := by
    unfold v
    rw [add_neg_cancel_left]
    exact (e.symm (step b)).property
  have twist (c : S) : (e.symm (step c)).val = g + (e.symm c).val + v := by
    let w := e.symm c
    let u := g + w.val - g
    have hu : H.l u = 0 := by
      unfold u
      rw [map_sub,map_add,w.property,add_zero,sub_self]
    have hc : c.val = R.act w.val b.val :=
      (congrArg Subtype.val (e.apply_symm_apply c).symm).trans (frameEq w)
    have start : R.act u (q b 0) = q c 0 := by
      rw [(q b).source,(q c).source,hc,← R.mul,← R.mul]
      unfold u
      rw [sub_add_cancel]
    have lift : (fun t => R.act u (q b t)) = fun t => q c t := by
      apply cover.eq_of_comp_eq (by fun_prop) (q c).continuous _ 0 start
      exact funext fun t => (moves _ _).trans (by rw [hu,fixes,hq]; exact (hq c t).symm)
    have target : (step c).val = R.act u (step b).val := by
      simpa only [Path.target] using (congrFun lift 1).symm
    have endB : (step b).val = R.act (e.symm (step b)).val b.val :=
      (congrArg Subtype.val (e.apply_symm_apply _).symm).trans (frameEq _)
    have endC : R.act (e.symm (step c)).val b.val = (step c).val :=
      (frameEq _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
    rw [endB,←R.mul] at target
    have hr := faithful R b.val (e.symm (step c)).property
      (show H.l (u + (e.symm (step b)).val) = 0 by
        rw [map_add,hu,(e.symm (step b)).property,add_zero]) (endC.trans target)
    rw [hr]
    unfold u v w
    rw [sub_eq_add_neg,add_assoc]
  have iter (n : ℕ) : (e.symm (step^[n] b)).val = n • g + n • v := by
    induction n with
    | zero =>
      have start : e.symm b = 0 := e.symm_apply_eq.mpr base.symm
      simp [start]
    | succ n ih =>
      rw [Function.iterate_succ_apply',twist,ih,succ_nsmul' g,succ_nsmul v]
      simp only [add_assoc]
  have close : s • g + s • v = j • central H z := by
    have left := coord (e.symm (step^[s] b))
    rw [e.apply_symm_apply,iter,hj] at left
    exact add_right_cancel (congrArg (fun w : H.W.TotalSpace => (w.snd : H.group)) left.symm)
  obtain ⟨O,law⟩ := affine (r := r) (s := s) (d := d) H one up tp z v dim ⟨j,close⟩
  refine ⟨O,fun c => ?_⟩
  obtain ⟨w,hw,eq⟩ := law (e.symm c)
  exact eq.trans (congrArg (chart H z) (Subtype.ext (hw.trans (twist c).symm)))

end
end Frontier.RudolphSeamReturn
