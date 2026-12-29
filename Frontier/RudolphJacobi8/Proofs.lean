module

public import Frontier.RudolphJacobi8.Statements

@[expose] public section


set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
open Frontier.RudolphBook4Model
open Frontier.RudolphAmbientMove Frontier.RudolphAmbient
namespace Frontier.RudolphJacobi8

private theorem live {f : E →L[ℝ] E} (i : Function.Injective f) : f.det ≠ 0 :=
  fun e => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp e) (LinearMap.ker_eq_bot.mpr i)

theorem steady : Path_Stmt := by
  intro A ca ia h
  by_contra! he
  have z : 0 ≤ (A 0).det := by rw [h]; simp [ContinuousLinearMap.det]
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' zero_le_one
    (ContinuousLinearMap.continuous_det.comp_continuousOn ca) (show (0:ℝ) ∈ Icc (A 1).det (A 0).det from ⟨he,z⟩)
  exact live (ia _ hu) eq

theorem analytic : Complex_Stmt := by
  intro f x hf hi
  have le : 0 ≤ (fderiv ℝ f x).det := by
    rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
    change 0 ≤ LinearMap.det ((fderiv ℂ f x).toLinearMap.restrictScalars ℝ)
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
    exact normSq_nonneg _
  exact lt_of_le_of_ne le (live hi).symm

theorem motion : Motion_Stmt := by
  intro F G mv x hx
  let A := fun t : ℝ => fderiv ℝ (atTime F t) (t • x)
  have inball (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t • x ∈ ball4 := by
    change normSq x.1 + normSq x.2 = 1 at hx
    change normSq (t • x.1) + normSq (t • x.2) ≤ 1
    rw [normSq_eq_norm_sq,norm_smul,mul_pow,normSq_eq_norm_sq,norm_smul,mul_pow,← mul_add,
      ← normSq_eq_norm_sq,← normSq_eq_norm_sq,hx,mul_one,Real.norm_eq_abs,sq_abs]
    nlinarith [ht.1,ht.2]
  have z : A 0 = .id ℝ E := by
    have eq : atTime F 0 =ᶠ[𝓝 (0:E)] id := by
      have lt : radiusSq 0 < 1 := by simp [radiusSq]
      filter_upwards [RudolphAmbientPatch.rsmooth.continuous.continuousAt.eventually (gt_mem_nhds lt)]
        with p hp
      exact mv.2 _ (le_of_lt hp)
    dsimp [A]
    rw [zero_smul,eq.fderiv_eq,fderiv_id]
  have c : ContinuousOn A (Icc 0 1) := by
    intro t ht
    let L := (0 : E →L[ℝ] ℝ).prod (.id ℝ E)
    have h : A =ᶠ[𝓝 t] fun u => (fderiv ℝ F (u,u • x)).comp L := by
      have cc : Continuous (fun u : ℝ => (u,u • x)) := by fun_prop
      filter_upwards [cc.continuousAt.eventually ((mv.1 t).1 _ (inball _ ht))] with u hu
      exact (((hu.1.differentiableAt (by simp)).hasFDerivAt).comp (u • x)
        ((hasFDerivAt_const u (u • x)).prodMk (hasFDerivAt_id _))).fderiv
    have d := (((mv.1 t).1 _ (inball _ ht)).self_of_nhds.1.continuousAt_fderiv (by simp))
    have cc : ContinuousAt (fun u : ℝ => (u,u • x)) t := by fun_prop
    exact ((ContinuousAt.clm_comp (d.comp (f := fun u : ℝ => (u,u • x)) cc) continuousAt_const).congr h.symm).continuousWithinAt
  have good := steady A c (fun t ht => immersion mv.1 t (inball _ ht)) z
  simpa only [A,one_smul,Positive] using good

end Frontier.RudolphJacobi8
end
