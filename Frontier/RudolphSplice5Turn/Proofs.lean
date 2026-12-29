module

public import Frontier.RudolphSplice5Turn.Statements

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
namespace Frontier.RudolphSplice5Turn

theorem split : Split_Stmt := by
  intro f
  obtain ⟨v,hv⟩ := pathLift (f.comp turn.toContinuousMap)
  have e (t : I) : Circle.exp (v t) = f (turn t) := DFunLike.congr_fun hv t
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (show Circle.exp (v 1) = Circle.exp (v 0)
    by rw [e,e,turn.target,turn.source])
  let u : C(I,ℝ) := ⟨fun t => v t - n • (2*Real.pi*(t:ℝ)),by fun_prop⟩
  have ends' : u 1 = u 0 := by
    simp [u,hn,zsmul_eq_mul]
  have q : IsQuotientMap turn := turn.continuous.isClosedMap.isQuotientMap turn.continuous
    RudolphBook4Angle.onto
  have same : Function.FactorsThrough u turn := by
    intro x y xy
    rcases lt_trichotomy x y with l|l|l
    · obtain ⟨rfl,rfl⟩ := ends l xy; exact ends'.symm
    · rw [l]
    obtain ⟨rfl,rfl⟩ := ends l xy.symm; exact ends'
  let g := q.lift u same
  refine ⟨n,g,?_⟩
  intro z
  obtain ⟨t,rfl⟩ := RudolphBook4Angle.onto z
  have read : g (turn t) = u t := DFunLike.congr_fun (q.lift_comp u same) t
  rw [read,← e]
  change _ = _ * Circle.exp (v t - n • (2*Real.pi*(t:ℝ)))
  rw [Circle.exp_sub,Circle.exp_zsmul,show Circle.exp (2*Real.pi*(t:ℝ)) = turn t from rfl,
    mul_div_cancel _ _]

private theorem power {s β} (T : Turn s β) (n : ℤ) :
    Turn s ⟨fun z => β z ^ n,by fun_prop⟩ := by
  obtain ⟨b,h,hb⟩ := T
  refine ⟨fun z => b z ^ n,fun z => by simp only [h,ContinuousMap.coe_mk,Circle.coe_zpow],?_⟩
  intro z hz
  obtain ⟨q,l⟩ := hb z hz
  let x : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; rwa [Metric.mem_sphere,dist_zero_right]⟩
  have nz : b z ≠ 0 := (h x).symm ▸ Circle.coe_ne_zero _
  constructor
  · filter_upwards [q,q.self_of_nhds.continuousAt.eventually_ne nz] with u hu ne
    cases n with
    | ofNat k => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using hu.pow k
    | negSucc k =>
      simp only [zpow_negSucc]
      exact (hu.pow (k+1)).inv (pow_ne_zero _ ne)
  intro e
  filter_upwards [l e] with z hz
  simp [hz]

private theorem once {s : ℝ} (hs : s^2 = 1) :
    ∃ (β : C(Circle,Circle)) (g : C(Circle,ℝ)), Turn s β ∧
      ∀ z, β z = z * Circle.exp (g z) := by
  obtain ⟨χ,sm,_,support,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_Ioi (a := (-4:ℝ)/5)) (isClosed_Ici (a := (-3:ℝ)/4))
    (Ici_subset_Ioi.mpr (by norm_num))
  let c : Circle := ⟨s • Complex.I,by
    change s • Complex.I ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_I,mul_one,Real.norm_eq_abs]
    nlinarith [sq_abs s,abs_nonneg s]⟩
  let L (z : ℂ) := (c:ℂ)*z
  have sl : ContDiff ℝ ∞ L := contDiff_const.mul contDiff_id
  let H (z : ℂ) := χ (L z).re • log (L z)
  let b (z : ℂ) := L z * exp (-H z)
  have good (z) (hz : z ∈ circle1) : ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ H u := by
    by_cases h : L z ∈ slitPlane
    · filter_upwards [sl.continuous.continuousAt.eventually (isOpen_slitPlane.eventually_mem h)] with y hy
      exact (sm.comp (reCLM.contDiff.comp sl)).contDiffAt.smul
        (((analyticAt_clog hy).restrictScalars (𝕜 := ℝ)).contDiffAt.comp y sl.contDiffAt)
    have e : ‖L z‖ = 1 := by rw [show L z = (c:ℂ)*z from rfl,norm_mul,Circle.norm_coe,one_mul]; exact hz
    have b : normSq (L z) = 1 := by rw [normSq_eq_norm_sq,e,one_pow]
    rw [mem_slitPlane_iff] at h
    push Not at h
    have re : (L z).re < (-4:ℝ)/5 := by rw [normSq_apply,h.2] at b; nlinarith [h.1]
    have zero : H =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(continuous_re.comp sl.continuous).continuousAt.eventually (gt_mem_nhds re)]
        with y hy
      have ey : χ (L y).re = 0 := by
        by_contra n
        have hit : (L y).re ∈ Function.support χ := n
        rw [support] at hit
        exact hy.not_gt hit
      simp [H,ey]
    filter_upwards [eventually_eventually_nhds.mpr zero] with y hy
    exact contDiffAt_const.congr_of_eventuallyEq hy
  have sv (z) (hz : z ∈ circle1) : ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ b u := by
    filter_upwards [good _ hz] with y h
    exact sl.contDiffAt.mul h.neg.cexp
  obtain ⟨u,hu⟩ := Circle.exp_surjective c
  have ch : Continuous (fun x : Circle => H x) := continuous_iff_continuousAt.mpr fun x =>
    ((good x (Circle.norm_coe _)).self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt)
  let g : C(Circle,ℝ) := ⟨fun z => u - (H z).im,continuous_const.sub (continuous_im.comp ch)⟩
  let β : C(Circle,Circle) := ⟨fun z => z * Circle.exp (g z),by fun_prop⟩
  refine ⟨β,g,⟨b,?_,fun z hz => ⟨sv z hz,?_⟩⟩,fun _ => rfl⟩
  · intro z
    have e : (H z).re = 0 := by
      simp only [H,smul_re,smul_eq_mul,log_re,L,norm_mul,Circle.norm_coe,one_mul,Real.log_one,mul_zero]
    have k : ((H z).im:ℂ)*Complex.I = H z := by apply Complex.ext <;> simp [e]
    change L z * exp (-H z) = ((z * Circle.exp (u - (H z).im) : Circle):ℂ)
    rw [sub_eq_add_neg,Circle.exp_add,hu,Circle.coe_mul,Circle.coe_mul,Circle.coe_exp,ofReal_neg,
      neg_mul,k]
    unfold L
    ring
  intro le
  have re : (L z).re = -(s*z.im) := by
    change ((s • Complex.I)*z).re = _
    rw [smul_mul_assoc,smul_re,I_mul_re,smul_eq_mul,mul_neg]
  have hi : (-3:ℝ)/4 < (L z).re := by linarith
  have nz : L z ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _) (norm_ne_zero_iff.mp
    ((show ‖z‖ = 1 from hz).trans_ne one_ne_zero))
  filter_upwards [(continuous_re.comp sl.continuous).continuousAt.eventually (lt_mem_nhds hi),
    sl.continuous.continuousAt.eventually_ne nz] with y hy ny
  have a := (one _).mp (show (-3:ℝ)/4 ≤ (L y).re from le_of_lt hy)
  simp only [b,H,a,one_smul,exp_neg,exp_log ny,mul_inv_cancel₀ ny]

theorem turn_support : Turn_Stmt := by
  intro s hs f
  obtain ⟨β,b,T,h⟩ := once hs
  obtain ⟨n,g,e⟩ := split f
  refine ⟨_,⟨fun z => (-n) • b z + g z,by fun_prop⟩,power T (-n),?_⟩
  intro z
  change Circle.exp ((-n) • b z + g z) = β z ^ (-n) * f z
  rw [h,e,Circle.exp_add,Circle.exp_zsmul,mul_zpow,mul_mul_mul_comm (z^(-n)),
    ← zpow_add,neg_add_cancel,zpow_zero,one_mul]

end Frontier.RudolphSplice5Turn
end
