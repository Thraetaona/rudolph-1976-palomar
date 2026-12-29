module

public import Frontier.RudolphClassical7Vertical.Statements
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome
namespace Frontier.RudolphClassical7Vertical

theorem physical {z} (hz : z ∈ circle1) : roof z.re = |z.im| := by
  have q : normSq z = 1 := by rw [normSq_eq_norm_sq,show ‖z‖ = 1 from hz,one_pow]
  rw [normSq_apply] at q
  rw [roof,show 1-z.re^2 = z.im^2 by nlinarith,Real.sqrt_sq_eq_abs]

theorem edgeVal {z} (hz : z ∈ circle1) : edge z = z := by
  unfold edge
  split
  · next p => apply Complex.ext <;> simp [top,physical hz,abs_of_nonneg p]
  next p => apply Complex.ext <;> simp [top,physical hz,abs_of_neg (lt_of_not_ge p)]

theorem endsEq {k} (h : Slack k) {z} (hz : z ∈ circle1) (p : z.im = 0) :
    vertical k =ᶠ[𝓝 z] standard := by
  have e : roof z.re < 1/2 := by rw [physical hz,p];norm_num
  filter_upwards [(roofC.comp continuous_re).continuousAt.eventually (gt_mem_nhds e)] with x hx
  change roof x.re < 1/2 at hx
  unfold vertical
  split
  · next l =>
    have j : edge x ∈ circle1 := by
      unfold edge
      split
      · exact topcircle l
      simpa [circle1] using topcircle l
    have u : |(edge x).im| ≤ 1/2 := by
      unfold edge
      split <;> simp [top,abs_of_pos l] <;> linarith
    rw [(h.2 _ j).1 u]
    have a : (edge x).re = x.re := by unfold edge; split <;> simp [top]
    apply Prod.ext
    · apply Complex.ext <;> simp [standard,a]
    simp [standard]
  rfl

theorem localEdge {z} (hz : z ∈ circle1) (h : z.im ≠ 0) :
    ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ edge x ∧ edge x ∈ circle1 ∧ 0 < roof x.re := by
  have p : 0 < roof z.re := by rw [physical hz];exact abs_pos.mpr h
  have c : ∀ᶠ x in 𝓝 z, (0 ≤ x.im ↔ 0 ≤ z.im) := by
    rcases h.lt_or_gt with l|l
    · filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds l)] with x hx
      exact iff_of_false hx.not_ge l.not_ge
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds l)] with x hx
    exact iff_of_true hx.le l.le
  filter_upwards [(roofC.comp continuous_re).continuousAt.eventually (lt_mem_nhds p),
    eventually_eventually_nhds.mpr c] with x q j
  change 0 < roof x.re at q
  have b : ContDiffAt ℝ ∞ (fun y : ℂ => top y.re) x :=
    mkSmooth reCLM.contDiff.contDiffAt
      ((contDiffAt_const.sub (reCLM.contDiff.contDiffAt.pow 2)).sqrt (roof_pos q).ne')
  refine ⟨?_,?_,q⟩
  · by_cases l : 0 ≤ z.im
    · exact b.congr_of_eventuallyEq (j.mono fun _ e => ite_eq_left (e.mpr l))
    exact (conjCLE.contDiff.contDiffAt.comp x b).congr_of_eventuallyEq
      (j.mono fun _ e => ite_eq_right (mt e.mp l))
  unfold edge
  split
  · exact topcircle q
  simpa [circle1] using topcircle q

theorem smoothV {k} (h : Slack k) : SmoothNear circle1 (vertical k) := by
  let S := {x | ContDiffAt ℝ ∞ (vertical k) x}
  refine ⟨interior S,isOpen_interior,?_,fun _ hy =>
    (show ContDiffAt ℝ ∞ (vertical k) _ from interior_subset hy).contDiffWithinAt⟩
  intro z hz
  apply mem_interior_iff_mem_nhds.mpr
  by_cases p : z.im = 0
  · filter_upwards [eventually_eventually_nhds.mpr (endsEq h hz p)] with x hx
    exact (show ContDiffAt ℝ ∞ standard x from contDiffAt_id.prodMk contDiffAt_const).congr_of_eventuallyEq hx
  filter_upwards [localEdge hz p] with x hx
  have s : ContDiffAt ℝ ∞ (fun y =>
      k (edge y) + (y.im - (edge y).im) • ((I,0):E)) x :=
    ((ksmooth h.1 hx.2.1).comp x hx.1).add
      ((imCLM.contDiff.contDiffAt.sub (imCLM.contDiff.contDiffAt.comp x hx.1)).smul contDiffAt_const)
  apply s.congr_of_eventuallyEq
  filter_upwards [(roofC.comp continuous_re).continuousAt.eventually (lt_mem_nhds hx.2.2)] with y q
  exact ite_eq_left q

theorem rimV {k} (h : Slack k) : EqOn (vertical k) k circle1 := by
  intro z hz
  by_cases p : z.im = 0
  · exact (endsEq h hz p).self_of_nhds.trans ((h.2 _ hz).1 (by simp [p])).symm
  simp [vertical,edgeVal hz,physical hz,abs_pos.mpr p]

theorem dirV {k} (h : Slack k) {z} (hz : z ∈ circle1) (n : z.im ≠ 0) :
    fderiv ℝ (radiusSq ∘ vertical k) z I = 2*(k z).1.im := by
  let f := fun t : ℝ => z + t • I
  have df : HasDerivAt f I 0 := by simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const I).const_add z
  have d := (rsmooth.contDiffAt.comp _ (smooth (smoothV h) hz).self_of_nhds).differentiableAt (by simp)
  have e := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 df (by simp [f])
  have l : ∀ᶠ t in 𝓝 (0:ℝ), (0 ≤ (f t).im ↔ 0 ≤ z.im) := by
    rcases n.lt_or_gt with a|a
    · filter_upwards [gt_mem_nhds (neg_pos.mpr a)] with t ht
      exact iff_of_false (not_le.mpr (by simp [f];linarith)) a.not_ge
    filter_upwards [lt_mem_nhds (neg_neg_of_pos a)] with t ht
    exact iff_of_true (by simp [f];linarith) a.le
  have j : HasDerivAt (fun t : ℝ => radiusSq (k z) + 2*(k z).1.im*t + t^2) (2*(k z).1.im) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).const_mul (2*(k z).1.im)).const_add
      (radiusSq (k z))).add ((hasDerivAt_id' (0:ℝ)).pow 2)
  apply e.unique
  apply j.congr_of_eventuallyEq
  filter_upwards [l] with t ht
  have m : (f t).re = z.re := by simp [f]
  have q : edge (f t) = z := by simpa only [edge,m,ht] using edgeVal hz
  simp only [Function.comp_apply,vertical,m,physical hz,ite_eq_left (abs_pos.mpr n),q]
  simp [f,radiusSq,normSq_apply]
  ring

theorem prescribe : Prescribe_Stmt := by
  intro k h
  refine ⟨smoothV h,rimV h,?_⟩
  intro z hz
  by_cases e : z.im = 0
  · let f := fun t : ℝ => t • z
    have d : HasDerivAt f z 1 := by simpa using! (hasDerivAt_id' (1:ℝ)).smul_const z
    have s := (rsmooth.contDiffAt.comp _ (smooth (smoothV h) hz).self_of_nhds).differentiableAt (by simp)
    have a := s.hasFDerivAt.comp_hasDerivAt_of_eq 1 d (by simp [f])
    have j : HasDerivAt (fun t : ℝ => t^2) 2 1 := by simpa using! (hasDerivAt_id' (1:ℝ)).pow 2
    have g := endsEq h hz e
    rw [← show f 1 = z by simp [f]] at g
    have q : outward (vertical k) z = 2 := by
      apply a.unique
      apply j.congr_of_eventuallyEq
      filter_upwards [d.continuousAt.eventually g] with t ht
      simp only [Function.comp_apply,ht,standard,radiusSq,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,f,normSq_eq_norm_sq,norm_smul,show ‖z‖ = 1 from hz,mul_one,Real.norm_eq_abs,sq_abs]
    rw [q]; norm_num
  have b := radial (smoothV h) _ hz (fun y hy => by rw [rimV h hy];exact h.1.round hy)
  have q := dirV h hz e
  have c : z.re*z.re+z.im*z.im = 1 := (normSq_apply _).symm.trans
    (by rw [normSq_eq_norm_sq,show ‖z‖ = 1 from hz,one_pow])
  have m : z.im • z + z.re • (I*z) = I := by
    apply Complex.ext <;> simp <;> nlinarith
  have q' := congrArg (fderiv ℝ (radiusSq ∘ vertical k) z) m
  rw [map_add,map_smul,map_smul,b,smul_zero,add_zero,smul_eq_mul,q] at q'
  unfold outward
  rcases lt_or_gt_of_ne e with a|a
  · by_contra! u; nlinarith [(h.2 _ hz).2.2 a]
  by_contra! u; nlinarith [(h.2 _ hz).2.1 a]

theorem verticalize : Vertical_Stmt := by
  intro k d h D
  obtain ⟨b,A,F⟩ := Frontier.RudolphClassical7Adjust.change h.1 D _ (prescribe h)
  refine ⟨b,A,fun _ hz => (F _ hz).self_of_nhds.trans (rimV h hz),
    fun _ hz p => (F _ hz).trans (endsEq h hz p),?_⟩
  intro s p
  filter_upwards [F _ (topcircle p),continuous_im.continuousAt.eventually
    (lt_mem_nhds (show 0 < (top s).im from p)),
    (roofC.comp continuous_re).continuousAt.eventually
      (lt_mem_nhds (show 0 < roof (top s).re from p))] with w e l q
  change 0 < roof w.re at q
  rw [e,vertical,ite_eq_left q,edge,ite_eq_left l.le]
  rfl

end Frontier.RudolphClassical7Vertical
end

