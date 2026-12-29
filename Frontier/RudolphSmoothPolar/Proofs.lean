module

public import Frontier.RudolphSmoothPolar.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology FormalMultilinearSeries Polynomial
open scoped ContDiff Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets

open Frontier.RudolphSmoothDetour
open Frontier.RudolphSmoothBraids
namespace Frontier.RudolphSmoothPolar

theorem tail : Tail_Stmt := by
  intro m a y r h
  let k := m+1
  let g : ℂ → ℂ := fun z => if z = 0 then a k else y z / z^k
  refine ⟨g, ?_, by simp [g,k], ?_⟩
  · refine ⟨ofScalars ℂ (fun i => a (i+k)), hasFPowerSeriesAt_iff'.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) h.radius] with z hz
    simp only [sub_zero, coeff_ofScalars, smul_eq_mul]
    by_cases zn : z = 0
    · subst z
      have eq : (fun i : ℕ => (0 : ℂ)^i * a (i+k)) =
          (fun i : ℕ => if i = 0 then a k else 0) := by
        funext i
        cases i <;> simp
      rw [eq, show g 0 = a k by simp [g]]
      exact hasSum_ite_eq 0 (a k)
    have hs := (hasSum_nat_add_iff' k).mpr (h.series z (by simpa using hz))
    have h0 : ∑ i ∈ Finset.range k, a i * z^i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [h.order i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), zero_mul]
    rw [h0,sub_zero] at hs
    simp only [g,ite_eq_right zn]
    convert hs.div_const (z^k) using 1
    funext i
    rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ zn), mul_comm]
  · intro u
    by_cases e : u = 0
    · subst u
      simp [(analytic m a y r h).2]
    change y u = u^k * _
    simp only [g,ite_eq_right e]
    rw [mul_div_cancel₀ _ (pow_ne_zero _ e)]

private abbrev V := ℝ × ℂ

/-- Simultaneously invert the radial scaling on all nearby rays by
an ordinary local inverse with derivative the identity at the origin. -/
private lemma radial_inverse (A : V → ℝ) (ha : AnalyticAt ℝ A 0)
    (h0 : A 0 = 1) (hp : ∀ x, 0 < A x) :
    ∃ B : V → ℝ, ∀ᶠ v in 𝓝 (0 : V), AnalyticAt ℝ B v ∧ 0 < B v ∧
      A (B v • v) * B v = 1 ∧ B (A v • v) * A v = 1 := by
  let F : V → V := fun v => A v • v
  have fa : AnalyticAt ℝ F 0 := ha.smul analyticAt_id
  have fc : ContDiffAt ℝ ω F 0 := fa.contDiffAt
  have f0 : F 0 = 0 := by simp [F]
  have fd : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) 0 := by
    have d := ((ha.contDiffAt (n := ∞)).differentiableAt (by simp)).hasFDerivAt
    apply (d.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : V))).congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    simp [h0]
  have nz : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let G := fc.localInverse fd nz
  have ga : AnalyticAt ℝ G 0 := by
    have H : AnalyticAt ℝ G (F 0) := (fc.to_localInverse fd nz).analyticAt
    rwa [f0] at H
  have g0 : G 0 = 0 := by
    have h : G (F 0) = 0 := fc.localInverse_apply_image fd nz
    rwa [f0] at h
  have left : ∀ᶠ v in 𝓝 (0 : V), G (F v) = v :=
    (fc.hasStrictFDerivAt' fd nz).eventually_left_inverse
  have right : ∀ᶠ v in 𝓝 (0 : V), F (G v) = v := by
    have h : ∀ᶠ v in 𝓝 (F 0), F (G v) = v :=
      (fc.hasStrictFDerivAt' fd nz).eventually_right_inverse
    rwa [f0] at h
  let B : V → ℝ := fun v => (A (G v))⁻¹
  have ba : AnalyticAt ℝ B 0 := (ha.fun_comp_of_eq ga g0).inv (hp _).ne'
  refine ⟨B, ?_⟩
  filter_upwards [ba.eventually_analyticAt,left,right] with v bv hl hr
  have e : B v • v = G v := by
    change A (G v) • G v = v at hr
    change (A (G v))⁻¹ • v = G v
    exact (congrArg (fun z => (A (G v))⁻¹ • z) hr.symm).trans
      (inv_smul_smul₀ (hp _).ne' _)
  refine ⟨bv, inv_pos.mpr (hp _), ?_, ?_⟩
  · rw [e]
    exact mul_inv_cancel₀ (hp _).ne'
  · change (A (G (F v)))⁻¹ * A v = 1
    rw [hl, inv_mul_cancel₀ (hp _).ne']

private def scale (m : ℕ) (g : ℂ → ℂ) (v : V) : ℝ :=
  Real.exp (Real.log (1 + v.1^2 * normSq (g v.2)) * ((↑(m*2) : ℝ)⁻¹))

private lemma scale_analytic (m : ℕ) {g : ℂ → ℂ} (h : AnalyticAt ℂ g 0) :
    AnalyticAt ℝ (scale m g) 0 := by
  have a : AnalyticAt ℝ (fun v : V => g v.2) 0 :=
    (h.restrictScalars (𝕜 := ℝ)).comp_of_eq analyticAt_snd rfl
  have re := (reCLM.analyticAt _).comp a
  have im := (imCLM.analyticAt _).comp a
  have ns : AnalyticAt ℝ (fun v : V => normSq (g v.2)) 0 :=
    (re.mul re).add (im.mul im)
  have b : AnalyticAt ℝ (fun v : V => 1 + v.1^2 * normSq (g v.2)) 0 :=
    analyticAt_const.add ((analyticAt_fst.pow 2).mul ns)
  have l : AnalyticAt ℝ (fun v : V => Real.log (1 + v.1^2 * normSq (g v.2))) 0 :=
    (analyticAt_log (x := 1 + (0 : V).1^2 * normSq (g (0 : V).2)) (by simp)).comp_of_eq b rfl
  exact (l.mul (analyticAt_const (v := ((↑(m*2) : ℝ)⁻¹)))).rexp

private lemma scale_power {m : ℕ} (hm : 0 < m) (g : ℂ → ℂ) (v : V) :
    (scale m g v)^(m*2) = 1 + v.1^2 * normSq (g v.2) := by
  have hp : 0 < 1 + v.1^2 * normSq (g v.2) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (normSq_nonneg _))
  unfold scale
  rw [← Real.rpow_def_of_pos hp,Real.rpow_inv_natCast_pow hp.le (by omega)]

private def ray (t : ℝ) (z : ℂ) (s : ℝ) : V := (t*s,s • z)

private lemma ray_norm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ circle1)
    {s : ℝ} (hs : 0 ≤ s) : ‖ray t z s‖ = s := by
  rw [ray,Prod.norm_mk,Real.norm_of_nonneg (mul_nonneg ht.1 hs), norm_smul,
    Real.norm_of_nonneg hs, show ‖z‖ = 1 from hz, mul_one, max_eq_right]
  exact mul_le_of_le_one_left hs ht.2

private lemma ray_smul (t : ℝ) (z : ℂ) (s a : ℝ) :
    a • ray t z s = ray t z (a*s) := by
  apply Prod.ext <;> simp only [ray,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    smul_smul,mul_left_comm]

private lemma level_power {m : ℕ} (hm : 0 < m) {g y : ℂ → ℂ}
    (h : ∀ u : ℂ, y u = u^(m+1) * g u) (t : ℝ) {z : ℂ} (hz : z ∈ circle1)
    {s : ℝ} (hs : 0 < s) :
    (scale m g (ray t z s) * s)^(m*2) = level m y t s z := by
  rw [mul_pow,scale_power hm,level,h,normSq_eq_norm_sq ((s • z)^(m+1) * g (s • z)),norm_mul,norm_pow,norm_smul,
    Real.norm_of_nonneg hs.le,show ‖z‖ = 1 from hz,mul_one,pow_succ]
  simp only [ray,normSq_eq_norm_sq,pow_mul]
  ring

private lemma scaled_le {m : ℕ} (hm : 0 < m) (g : ℂ → ℂ) (v : V) :
    1 ≤ scale m g v := by
  have hp : 0 < scale m g v := Real.exp_pos _
  apply (pow_le_pow_iff_left₀ zero_le_one hp.le (show m*2 ≠ 0 by omega)).mp
  rw [one_pow, scale_power hm]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (normSq_nonneg _))

private lemma thin {m : ℕ} {g y : ℂ → ℂ} (ha : AnalyticAt ℂ g 0)
    (h : ∀ u : ℂ, y u = u^(m+1) * g u) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ u : ℂ, ‖u‖ ≤ ρ → ‖y u‖ < ρ^m := by
  have cont : ContinuousAt (fun u : ℂ => ‖u‖ * ‖g u‖) 0 :=
    continuousAt_id.norm.mul ha.continuousAt.norm
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (cont.eventually_lt continuousAt_const (by simp : ‖(0 : ℂ)‖ * ‖g 0‖ < 1))
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with ρ hρ hlt
  intro u hu
  have hp : 0 < ρ := hρ
  have h1 : ‖u‖ * ‖g u‖ < 1 := hd (by rw [dist_zero_right]; exact hu.trans_lt hlt)
  rw [h,norm_mul,norm_pow,pow_succ,mul_assoc]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu m)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_lt
      (mul_lt_of_lt_one_right (pow_pos hp _) h1)

theorem polar : Polar_Stmt := by
  intro m a y r h
  obtain ⟨g,ha,_,he⟩ := tail m a y r h
  let A := scale m g
  have hp (v : V) : 0 < A v := Real.exp_pos _
  obtain ⟨B,hB⟩ := radial_inverse A (scale_analytic m ha) (by simp [A,scale]) hp
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hB
  filter_upwards [(radius m a y r h).1, thin ha he,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with ρ good th lt
  let R : ℝ × ℂ → ℝ := fun p => B (ray p.1 p.2 ρ) * ρ
  have hρ := good.1
  have near (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : z ∈ circle1)
      (s : ℝ) (hs : 0 < s) (le : s ≤ ρ) : dist (ray t z s) 0 < δ := by
    rw [dist_zero_right,ray_norm ht hz hs.le]
    exact le.trans_lt lt
  have pos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : z ∈ circle1) :
      0 < R (t,z) := mul_pos (hd (near t ht z hz ρ hρ le_rfl)).2.1 hρ
  have solve (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : z ∈ circle1) :
      A (ray t z (R (t,z))) * R (t,z) = ρ := by
    have h1 := (hd (near t ht z hz ρ hρ le_rfl)).2.2.1
    rw [ray_smul] at h1
    dsimp only [R]
    rw [← mul_assoc, h1,one_mul]
  have bound (t : ℝ) (z : ℂ) (s : ℝ) (hs : 0 < s)
      (eq : A (ray t z s) * s = ρ) : s ≤ ρ :=
    (le_mul_of_one_le_left hs.le (scaled_le h.positive g _)).trans_eq eq
  refine ⟨R,good,th,?_,pos,fun t ht z hz => bound t z _ (pos t ht z hz) (solve t ht z hz),?_⟩
  · intro t ht z hz
    have ray_a : AnalyticAt ℝ (fun p : ℝ × ℂ => ray p.1 p.2 ρ) (t,z) :=
      (analyticAt_fst.mul (analyticAt_const (v := ρ))).prod
        ((analyticAt_const (v := ρ)).smul analyticAt_snd)
    exact ((hd (near t ht z hz ρ hρ le_rfl)).1.comp_of_eq ray_a rfl).mul analyticAt_const
  · intro t ht z hz s hs
    rw [← level_power h.positive he t hz hs, ← pow_mul,
      pow_left_inj₀ (mul_pos (hp _) hs).le hρ.le (by have := h.positive; omega)]
    constructor
    · intro eq
      have le := bound t z s hs eq
      have h2 := (hd (near t ht z hz s hs le)).2.2.2
      rw [ray_smul,eq] at h2
      exact (show R (t,z) = s from calc
        R (t,z) = B (ray t z ρ) * ρ := rfl
        _ = B (ray t z ρ) * (A (ray t z s) * s) := congrArg (B (ray t z ρ) * ·) eq.symm
        _ = s := by rw [← mul_assoc,h2,one_mul]).symm
    · rintro rfl
      exact solve t ht z hz

end Frontier.RudolphSmoothPolar
end
