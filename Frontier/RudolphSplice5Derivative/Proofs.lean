module

public import Frontier.RudolphSplice5Derivative.Statements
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
open Frontier.RudolphSplice5Choice
open Frontier.RudolphSplice5Coordinates
namespace Frontier.RudolphSplice5Derivative

private theorem alpha_scale (k : Loop) (w z d : ℂ) (t : ℝ) :
    alpha k w z (t • d) = t * alpha k w z d := by
  have a : argX w z (t • d) = (t:ℂ) * argX w z d := by
    unfold argX
    rw [real_smul]
    ring
  simp only [alpha,a,mul_re,ofReal_re,ofReal_im]
  ring

private theorem beta_scale (k : Loop) (w z d : ℂ) (t : ℝ) :
    beta k w z (t • d) = (t:ℂ) * beta k w z d := by
  have a : argX w z (t • d) = (t:ℂ) * argX w z d := by
    unfold argX
    rw [real_smul]
    ring
  simp only [beta,a,alpha_scale,ofReal_mul]
  ring

private theorem mass_scale (k : Loop) (w z d : ℂ) (t : ℝ) :
    mass k w z (t • d) = t ^ 2 * mass k w z d := by
  simp only [mass,alpha_scale,beta_scale,map_mul,normSq_ofReal]
  ring

private theorem perp (k : Loop) (w : ℂ) {z} (hz : z ∈ circle1) (d : ℂ) (t : ℝ) :
    liftK k w (z,t • d) = Real.sqrt (1-t^2*mass k w z d) • k z +
      t • RudolphSplice5Body.normal k w z d := by
  simp only [liftK,size,dc hz,show ‖z‖ = 1 from hz,mul_one,mass_scale,beta_scale,alpha_scale,
    RudolphSplice5Body.normal]
  apply Prod.ext <;>
    simp only [emit,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,real_smul,ofReal_mul] <;>
    ring

private theorem radial (k : Loop) (w : ℂ) {z} (hz : z ∈ circle1)
    {t : ℝ} (ht : 0 < t) : liftK k w (t • z,0) = t • k z := by
  have n : ‖t • z‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    show ‖z‖ = 1 from hz,mul_one]
  have d : dir (t • z) = z := by rw [dir,n,inv_smul_smul₀ ht.ne']
  simp only [liftK,size,d,n]
  apply Prod.ext <;> simp [emit,mass,beta,alpha,argX,real_smul,mul_comm]

private theorem direction {k w} (h : Knot k) (g : Good k w) {z} (hz : z ∈ circle1)
    {a : ℝ → E} {x y : E} {t : ℝ} (e : a t = (z,0)) (da : HasDerivAt a x t)
    (du : HasDerivAt (liftK k w ∘ a) y t) : frame k w z x = y := by
  have sm := (ambient h g (z,0) ⟨hz,rfl⟩).2.self_of_nhds.1
  rw [← e] at sm
  have l := (((sm.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t da).unique du
  rw [e] at l
  exact l

theorem formula : Formula_Stmt := by
  intro k w h g z hz
  refine ⟨?_,?_,?_⟩
  · let a : ℝ → E := fun t => (t • z,0)
    have da : HasDerivAt a (z,0) 1 := by
      simpa using! ((hasDerivAt_id' (1:ℝ)).smul_const z).prodMk (hasDerivAt_const _ (0:ℂ))
    apply direction h g hz (show a 1 = (z,0) by simp [a]) da
    have d : HasDerivAt (fun t : ℝ => t • k z) (k z) 1 := by
      simpa using! (hasDerivAt_id' (1:ℝ)).smul_const (k z)
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    exact radial k w hz ht
  · let a : ℝ → E := fun t => (wheel t*z,0)
    have da : HasDerivAt a (I*z,0) 0 := by
      simpa [wheel] using! ((wheel_deriv 0).mul_const z).prodMk (hasDerivAt_const _ (0:ℂ))
    apply direction h g hz (show a 0 = (z,0) by simp [a,wheel]) da
    exact (spin_deriv h hz).congr_of_eventuallyEq
      (Eventually.of_forall fun t => core_val k w _ (spin hz t))
  intro d
  let a : ℝ → E := fun t => (z,t • d)
  have da : HasDerivAt a (0,d) 0 := by
    simpa using! (hasDerivAt_const (0:ℝ) z).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const d)
  apply direction h g hz (show a 0 = (z,0) by simp [a]) da
  have b : HasDerivAt (fun t : ℝ => 1 - t^2*mass k w z d) 0 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (mass k w z d)).const_sub 1
  have c : HasDerivAt (fun t : ℝ => Real.sqrt (1-t^2*mass k w z d)) 0 0 := by
    simpa using! b.sqrt (by simp)
  have dn := (c.smul_const (k z)).add
    ((hasDerivAt_id' (0:ℝ)).smul_const (RudolphSplice5Body.normal k w z d))
  rw [zero_smul,zero_add,one_smul] at dn
  exact dn.congr_of_eventuallyEq (Eventually.of_forall fun t => perp k w hz d t)

private theorem split {z} (hz : z ∈ circle1) (p : E) :
    ∃ a b : ℝ, p = a • (z,0) + b • (I*z,0) + (0,p.2) := by
  let x := p.1/z
  refine ⟨x.re,x.im,?_⟩
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.smul_fst,real_smul,add_zero,← mul_assoc,← add_mul,
      Complex.re_add_im]
    exact (div_mul_cancel₀ p.1 (cnz hz)).symm
  · simp

theorem nonsingular : Nonsingular_Stmt := by
  intro k w h g z hz
  obtain ⟨A,B,C⟩ := formula h g z hz
  have kernel (p : E) (e : frame k w z p = 0) : p = 0 := by
    obtain ⟨a,b,r⟩ := split hz p
    rw [r,map_add,map_add,map_smul,map_smul,A,B,C] at e
    obtain ⟨da,db,dp⟩ := RudolphSplice5Body.span h g z hz a b p.2 e
    rw [r,da,db,dp]
    simp
  intro p q e
  exact sub_eq_zero.mp (kernel (p-q) (by rw [map_sub,e,sub_self]))

theorem bare : Bare_Stmt := by
  intro s _ k f
  obtain ⟨w,g⟩ := good f.1
  refine ⟨liftK k w,fun p hp => ⟨(ambient f.1 g p hp).1,?_,(ambient f.1 g p hp).2,
    idle f g p hp⟩⟩
  change Function.Injective (fderiv ℝ (liftK k w) (p.1,p.2))
  rw [show p.2 = 0 from hp.2]
  exact nonsingular f.1 g p.1 hp.1

end Frontier.RudolphSplice5Derivative
end
