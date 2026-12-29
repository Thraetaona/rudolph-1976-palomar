module

public import Frontier.RudolphSplice5Choice.Statements
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Prod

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
open Frontier.RudolphSplice5Refit Frontier.RudolphSplice5Shift Frontier.RudolphBook4Frame
  Frontier.RudolphAmbientPatch Frontier.RudolphAmbientSum
open scoped ContDiff
open Frontier.RudolphSplice5Body
namespace Frontier.RudolphSplice5Choice

-- The circle path and derivative follow RudolphOrientedLink.
theorem wheel_deriv (x : ℝ) : HasDerivAt wheel (I * wheel x) x := by
  have d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using! (ofRealCLM.hasDerivAt (x := x))
  change HasDerivAt (fun t : ℝ => Complex.exp (t * I)) (I * Complex.exp (x * I)) x
  simpa [mul_comm] using! (d.mul_const I).cexp

theorem spin {z} (hz : z ∈ circle1) (t : ℝ) : wheel t*z ∈ circle1 := by
  change ‖wheel t*z‖ = 1
  rw [norm_mul,show ‖wheel t‖ = 1 from Circle.norm_coe _,one_mul]
  exact hz

theorem ksmooth {k} (h : Knot k) {z} (hz : z ∈ circle1) : ContDiffAt ℝ ∞ k z := by
  obtain ⟨_,op,sub,sm⟩ := h.smooth
  exact sm.contDiffAt (op.mem_nhds (sub hz))

theorem spin_deriv {k} (h : Knot k) {z} (hz : z ∈ circle1) :
    HasDerivAt (fun t => k (wheel t*z)) (tangent k z) 0 := by
  let g := fun t : ℝ => wheel t*z
  have e : g 0 = z := by simp [g,wheel]
  have dg : HasDerivAt g (I*z) 0 := by
    simpa [wheel] using! (wheel_deriv 0).mul_const z
  have dk : DifferentiableAt ℝ k (g 0) := by
    rw [e]
    exact (ksmooth h hz).differentiableAt (by simp)
  have q := dk.hasFDerivAt.comp_hasDerivAt 0 dg
  rw [e] at q
  exact q

private theorem radial (x : E) (h : x ∈ sphere3) : fderiv ℝ radiusSq x x = 2 := by
  let a := fun t : ℝ => t • x
  have da : HasDerivAt a x 1 := by simpa using! (hasDerivAt_id' (1:ℝ)).smul_const x
  have dr := ((rsmooth.differentiable (by simp)) (a 1)).hasFDerivAt.comp_hasDerivAt 1 da
  have d : HasDerivAt (radiusSq ∘ a) 2 1 := by
    have d' : HasDerivAt (fun t : ℝ => t^2) 2 1 := by
      simpa using! (hasDerivAt_id' (1:ℝ)).pow 2
    apply d'.congr_of_eventuallyEq
    filter_upwards with t
    have hx : ‖x.1‖^2 + ‖x.2‖^2 = 1 := by
      simpa only [radiusSq,normSq_eq_norm_sq] using (show radiusSq x = 1 from h)
    simp only [Function.comp_apply,a,radiusSq,Prod.smul_fst,Prod.smul_snd,normSq_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_add,hx,mul_one]
  simpa [a] using dr.unique d

private theorem not_radial {k} (h : Knot k) {z} (hz : z ∈ circle1) (a : ℝ)
    (eq : tangent k z = a • k z) : False := by
  let f := fun t => k (wheel t*z)
  have df : HasDerivAt f (tangent k z) 0 := spin_deriv h hz
  have dr := ((rsmooth.differentiable (by simp)) (f 0)).hasFDerivAt.comp_hasDerivAt 0 df
  have dc : HasDerivAt (radiusSq ∘ f) 0 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => h.round (spin hz t))
  have d := dr.unique dc
  rw [show f 0 = k z by simp [f,wheel],eq,map_smul,radial _ (h.round hz),smul_eq_mul] at d
  rw [show a = 0 by linarith,zero_smul] at eq
  exact h.regular z hz eq

theorem coords : Coords_Stmt := by
  intro k h z hz
  have K := ksmooth h hz
  have T : ContDiffAt ℝ ∞ (tangent k) z :=
    (K.fderiv_right (by simp)).clm_apply (contDiffAt_const.mul contDiffAt_id)
  refine ⟨?_,?_,?_⟩
  · exact imCLM.contDiff.contDiffAt.comp z
      ((T.fst.mul (conjCLE.contDiff.contDiffAt.comp z K.fst)).add
       (T.snd.mul (conjCLE.contDiff.contDiffAt.comp z K.snd)))
  · exact (K.fst.mul T.snd).sub (K.snd.mul T.fst)
  by_contra! q
  let a := along (k z) (tangent k z)
  have ha : a.im = 0 := q.1
  have he : (a.re : ℂ) = a := by simpa [ha] using a.re_add_im
  have hv : across (k z) (tangent k z) = 0 := q.2
  have e := (emissions _ (h.round hz)).1 (tangent k z)
  rw [hv,← show (a.re:ℂ) = along (k z) (tangent k z) from he] at e
  apply not_radial h hz a.re
  rw [← e]
  apply Prod.ext <;> simp [emit,real_smul,mul_comm]

theorem slopes_dim : Slopes_Stmt := by
  intro k h
  let D := { t | u k (wheel t) ≠ 0 }
  have d : DifferentiableOn ℝ (fun t => v k (wheel t) / (u k (wheel t) : ℂ)) D := by
    intro t ht
    obtain ⟨a,b,_⟩ := coords h (wheel t) (Circle.norm_coe _)
    have dx := (wheel_deriv t).differentiableAt
    have dn : (u k (wheel t):ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
    exact (((b.differentiableAt (by simp)).comp t dx).div
      (ofRealCLM.differentiableAt.comp t ((a.differentiableAt (by simp)).comp t dx)) dn).differentiableWithinAt
  refine d.dimH_image_le.trans ((dimH_mono (subset_univ D)).trans ?_)
  simp [Real.dimH_univ_eq_finrank]

theorem good : Good_Stmt := by
  intro k h
  have small : slopes k ∪ {0} ≠ univ := by
    intro e
    have t : dimH (univ : Set ℂ) ≤ 1 := by
      rw [← e,dimH_union,dimH_singleton]
      exact max_le (slopes_dim h) (by simp)
    rw [Real.dimH_univ_eq_finrank,Complex.finrank_real_complex] at t
    norm_num at t
  have ex : ∃ w, w ∉ slopes k ∪ {0} := by
    by_contra! q
    exact small (eq_univ_of_forall q)
  obtain ⟨w,hw⟩ := ex
  refine ⟨w,fun h0 => hw (Or.inr h0),?_⟩
  intro z hz h0
  have e := sub_eq_zero.mp h0
  have n : u k z ≠ 0 := by
    intro hu
    have hv : v k z = 0 := by simpa [hu] using e
    exact ((coords h z hz).2.2.resolve_left (not_not.mpr hu)) hv
  let p : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hz⟩
  obtain ⟨t,ht⟩ := Circle.exp_surjective p
  have wt : wheel t = z := congrArg Subtype.val ht
  apply hw
  left
  refine ⟨t,show u k (wheel t) ≠ 0 by rw [wt]; exact n,?_⟩
  dsimp only
  rw [wt,div_eq_iff (ofReal_ne_zero.mpr n)]
  exact e

end Frontier.RudolphSplice5Choice
end
