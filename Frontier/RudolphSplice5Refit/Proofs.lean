module

public import Frontier.RudolphSplice5Refit.Statements

@[expose] public section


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
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift Frontier.RudolphSplice5Unary
  Frontier.RudolphBook4Angle Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Bridge Frontier.RudolphCapPage Frontier.RudolphDiskExterior
  Frontier.RudolphMeridianLog Frontier.RudolphCircle
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Ring
open Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Window
open Frontier.RudolphSplice5Turn Frontier.RudolphSplice5Sides
open Frontier.RudolphSplice5Mark
namespace Frontier.RudolphSplice5Refit

theorem twist_centered : Twist_Stmt := by
  rintro s k T β ⟨h,H,read⟩ ⟨b,hb,sb⟩
  let F (x : E) := (x.1,b x.1*x.2)
  let G (x : E) := (x.1,(b x.1)⁻¹*x.2)
  refine ⟨h ∘ F,?_,?_⟩
  · intro p hp
    obtain ⟨eq,i,q,same⟩ := H p hp
    have e : F p = p := by exact Prod.ext rfl (show b p.1 * p.2 = p.2 by rw [show p.2 = 0 from hp.2,mul_zero])
    obtain ⟨sm,fix⟩ := sb p.1 hp.1
    have n : b p.1 ≠ 0 := by
      let z : Circle := ⟨p.1,by change p.1 ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hp.1⟩
      exact (hb z).symm ▸ Circle.coe_ne_zero _
    have sf : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ F x := by
      filter_upwards [continuousAt_fst.eventually sm] with x hx
      exact contDiffAt_fst.prodMk ((hx.comp x contDiffAt_fst).mul contDiffAt_snd)
    have sF := sf.self_of_nhds
    have sG : ContDiffAt ℝ ∞ G (F p) := by
      rw [e]
      exact contDiffAt_fst.prodMk (((sm.self_of_nhds.inv n).comp _ contDiffAt_fst).mul contDiffAt_snd)
    have inj : Function.Injective (fderiv ℝ F p) := by
      apply RudolphBook4Model.left sF sG
      filter_upwards [continuousAt_fst.eventually (sm.self_of_nhds.continuousAt.eventually_ne n)]
        with x hn
      exact Prod.ext rfl (inv_mul_cancel_left₀ hn _)
    have sh : ContDiffAt ℝ ∞ h (F p) := e.symm ▸ q.self_of_nhds.1
    refine ⟨by rw [Function.comp_apply,e,eq],?_,?_,?_⟩
    · rw [fderiv_comp p (sh.differentiableAt (by simp)) (sF.differentiableAt (by simp)),e]
      exact i.comp inj
    · filter_upwards [sf,sF.continuousAt.eventually (show ∀ᶠ x in 𝓝 (F p),
        ContDiffAt ℝ ∞ h x ∧ (h x ∈ sphere3 ↔ x.1 ∈ circle1) from by rw [e]; exact q)] with x a t
      exact ⟨t.1.comp x a,t.2⟩
    intro he
    filter_upwards [same he,continuousAt_fst.eventually (fix (by rw [he,mul_zero]; norm_num))]
      with x hx h1
    change h (x.1,b x.1*x.2) = _
    rw [h1,one_mul]; exact hx
  filter_upwards [read] with r hr
  intro z y hy
  have e : ‖(β z:ℂ)*y‖ ≤ r := by simpa using hy
  simp only [twist,hr _ _ e,Function.comp_apply,F,hb]

private theorem prep {k : Loop} {s : ℝ} (free : FreeSide s k) (f : Bare s k) :
    ∃ e : Local, Frame k e ∧ Centered k (fun x => e (x.1,x.2)) ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x ∈ solid a,
        (s*(x.1:ℂ).im ≤ 1/2 ∧ e (x.1,x.2) = initial x) ∨
        (1/4 < s*(initial x).1.im ∧ 1/4 < s*(e (x.1,x.2)).1.im) := by
  obtain ⟨h,H⟩ := f
  have q : Centered k (fun x => h (x.1,x.2)) :=
    ⟨h,fun p hp => ⟨(H p hp).1,(H p hp).2.1,(H p hp).2.2.1,
      fun e => (H p hp).2.2.2 (by rw [e,mul_zero]; norm_num)⟩,
      Eventually.of_forall fun _ _ _ _ => rfl⟩
  obtain ⟨e,m,read⟩ := RudolphSplice5Germ.independent free.1 q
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
  intro m W s k hs free bare book
  obtain ⟨e,H,K,P⟩ := prep free bare
  obtain ⟨r,T⟩ := (RudolphSplice5Ring.ring H).exists
  filter_upwards [corridor book T,P] with a j ctl
  obtain ⟨ha,lt,S,cp,i,j,L⟩ := j
  obtain ⟨β,hβ,signed⟩ := RudolphSplice5Mark.mark T ha lt L hs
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

theorem framing : Framing_Stmt := by
  intro H m W p j _ s h k f
  exact refit h f (H s h k f)

end Frontier.RudolphSplice5Refit
end
