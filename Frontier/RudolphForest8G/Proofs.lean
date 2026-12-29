module

public import Frontier.RudolphForest8G.Statements

@[expose] public section


set_option maxHeartbeats 1700000
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift
open Frontier.RudolphSplice5Unary Frontier.RudolphSplice5Gauge
open Frontier.RudolphCrop7
open Frontier.RudolphSlide7 Frontier.RudolphSingular Frontier.RudolphZHolonomy
  Frontier.RudolphSurface7IWall Frontier.RudolphSurface6KPath Frontier.RudolphCircle
open Frontier.RudolphDiameter7
open Frontier.RudolphBook4Angle Frontier.RudolphBook4Shear Frontier.RudolphBook4Bridge
  Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked Frontier.RudolphSplice5Refit
  Frontier.RudolphSplice5Mark Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Ring
  Frontier.RudolphSplice5Turn Frontier.RudolphRouted7
namespace Frontier.RudolphForest8

open Frontier.RudolphSplice5Germ

private theorem prep {k : Loop} {s : ℝ} (free : FreeSide s k) (f : Bare s k) :
    ∃ e : Local, Lamp k e ∧ Centered k (fun x => e (x.1,x.2)) ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x ∈ solid a,
        (s*(x.1:ℂ).im ≤ 1/2 ∧ e (x.1,x.2) = initial x) ∨
        (1/4 < s*(initial x).1.im ∧ 1/4 < s*(e (x.1,x.2)).1.im) := by
  obtain ⟨h,H⟩ := f
  have q : Centered k (fun x => h (x.1,x.2)) :=
    ⟨h,fun p hp => ⟨(H p hp).1,(H p hp).2.1,(H p hp).2.2.1,
      fun e => (H p hp).2.2.2 (by rw [e,mul_zero]; norm_num)⟩,
      Eventually.of_forall fun _ _ _ _ => rfl⟩
  obtain ⟨e,m,read⟩ := coreLamp free.1 q
  refine ⟨e,m,⟨h,fun p hp => ⟨(H p hp).1,(H p hp).2.1,(H p hp).2.2.1,fun d => (H p hp).2.2.2 (by rw [d,mul_zero]; norm_num)⟩,?_⟩,?_⟩
  · filter_upwards [read] with a ha
    exact fun z y hy => (ha z y hy).symm
  let U := {x : E | (s*x.1.im ≤ 1/2 ∧ h x = RudolphSplice5Germ.base x) ∨
    (1/4 < s*(RudolphSplice5Germ.base x).1.im ∧ 1/4 < s*(h x).1.im)}
  have sub : Core ⊆ interior U := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    rcases le_or_gt (s*p.1.im) (3/8) with l|l
    · have bound : s*p.1.im < 1/2 := by linarith
      have c : ContinuousAt (fun y : E => s*y.1.im) p := by fun_prop
      filter_upwards [(H p hp).2.2.2 l,c.eventually (gt_mem_nhds bound)] with y hy ne
      exact Or.inl ⟨le_of_lt ne,hy⟩
    have ep : (RudolphSplice5Germ.base p).1.im = p.1.im :=
      by simp [RudolphSplice5Germ.base,show p.2 = 0 from hp.2]
    have high : 1/4 < s*(h p).1.im := by
      rw [(H p hp).1]
      obtain ⟨low,high⟩ := free.2 p.1 hp.1
      rcases le_or_gt (s*p.1.im) (1/2) with j|j
      · rw [low j]; change 1/4 < s*p.1.im; linarith
      linarith [high j]
    have c : ContinuousAt (fun x : E => s*(RudolphSplice5Germ.base x).1.im) p :=
      by unfold RudolphSplice5Germ.base; fun_prop
    have d : ContinuousAt (fun x : E => s*(h x).1.im) p := continuousAt_const.mul
      (continuous_im.continuousAt.comp (H p hp).2.2.1.self_of_nhds.1.continuousAt.fst)
    have b : 1/4 < s*(RudolphSplice5Germ.base p).1.im := by rw [ep]; linarith
    filter_upwards [c.eventually (lt_mem_nhds b),d.eventually (lt_mem_nhds high)] with y hb hd
    exact Or.inr ⟨hb,hd⟩
  filter_upwards [thin isOpen_interior sub,read] with a l eq
  intro x hx
  have z := interior_subset (l x.1 (Circle.norm_coe _) x.2 hx)
  rw [← eq _ _ hx]
  exact z

theorem refit : Refit_Stmt := by
  intro m W s k hs free book
  have bare := RudolphSplice5Derivative.bare s hs k free
  obtain ⟨e,H,K,P⟩ := prep free bare
  obtain ⟨r,T⟩ := (RudolphSplice5Ring.ring H.1).exists
  filter_upwards [corridorTree T H book hs,P] with a j ctl
  obtain ⟨ha,lt,β,hβ,signed⟩ := j

  refine ⟨_,(twist_tube (RudolphSplice5Ring.tube T ha lt.le).1 β).1,?_,twist_centered K hβ,signed⟩
  intro x hx hit
  let y : Point := (x.1,(β x.1:ℂ)*x.2)
  have ny : ‖y.2‖ = ‖x.2‖ := by simp [y]
  have ym : y ∈ solid a := ny.le.trans hx
  have eq : (initial y).1 = (initial x).1 := by
    unfold initial RudolphLongitude.chart
    rw [normSq_eq_norm_sq,ny,normSq_eq_norm_sq]
  rcases ctl y ym with ⟨b,l⟩|⟨i,j⟩
  · obtain ⟨f,hf,g⟩ := hβ
    have one : (β x.1:ℂ) = 1 :=
      (hf x.1).symm.trans ((g x.1 (Circle.norm_coe _)).2 b).self_of_nhds
    exact l.trans (congrArg initial (show y = x by simp [y,one]))
  rcases hit with p|p
  · rw [eq] at i
    exact (i.not_ge p).elim
  exact (j.not_ge p).elim


theorem pair : Pair_Stmt := by
  intro mob p q W a b c Sp L R
  obtain ⟨x,y,z,l,r,e,u,v,sp⟩ := slack Sp
  obtain ⟨T,R,t,g,q⟩ := merge (W := W) sp (refit (by norm_num) u (move mob _ l L))
    (refit (by norm_num) v (move mob _ r R))
  exact move mob W (.symm _ _ e) ⟨T,R,t,bright sp.result g,q⟩

theorem branches (mob : Mobility) {m : ℕ} {W : Fin m → Chart} {Y : Fin m → Loop}
    (r : ∀ j, Tube (W j) (1/4) ∧ Bright (Y j) (W j))
    {xs : List Loop} {k : Loop} (s : HasSum xs k) :
    ∀ (p : ℕ) (j : Fin p → Fin m), xs = List.ofFn (Y ∘ j) → Grove (W ∘ j) k := by
  induction s with
  | nil k _ iso =>
    intro p j e
    have n : p = 0 := by simpa using congrArg List.length e.symm
    subst p
    exact move mob _ iso (nil _)
  | one a k _ _ iso =>
    intro p j e
    have n : p = 1 := by simpa using congrArg List.length e.symm
    subst p
    have g : a = Y (j 0) := by simpa [List.ofFn_succ] using e
    subst a
    exact move mob _ iso (one _ (r _).1 (r _).2)
  | @join xs ys a d c k _ _ sp _ iso il ir =>
    intro p j e
    have n : p = xs.length + ys.length := by simpa using congrArg List.length e.symm
    subst p
    let x : Fin xs.length → Fin m := j ∘ Fin.castAdd ys.length
    let y : Fin ys.length → Fin m := j ∘ Fin.natAdd xs.length
    have split : xs ++ ys = List.ofFn (Y ∘ x) ++ List.ofFn (Y ∘ y) := by
      rw [List.ofFn_add] at e
      exact e
    obtain ⟨ex,ey⟩ := List.append_inj split (by simp)
    exact move mob _ iso (pair (W := W ∘ j) mob sp (il _ x ex) (ir _ y ey))

theorem assemble : Assemble_Stmt := by
  intro M m W Y r k h
  exact branches M r h m id rfl

end Frontier.RudolphForest8
end
