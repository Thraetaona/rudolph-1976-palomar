module

public import Frontier.RudolphAnnulus8A.Statements
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
  Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust
  Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
  Frontier.RudolphClassical7Wide Frontier.RudolphClassical7Widen
namespace Frontier.RudolphAnnulus8A

open Frontier.RudolphClassical7Track

variable {k l a : Loop} {r : ℝ} {H : Family} {z : ℂ}

theorem dirScale (p : 0 < r) (z : ℂ) : dir (r • z) = dir z := by
  rw [dir,dir,normS p,smul_smul,mul_inv_rev,inv_mul_cancel_right₀ p.ne']

theorem cscale (k : Loop) (p : 0 < r) (z : ℂ) : cone k (r • z) = r • cone k z := by
  rw [cone,cone,dirScale p,normS p,mul_smul]

theorem cunit (k : Loop) (h : z ∈ circle1) : cone k z = k z := by
  rw [cone,dc h,show ‖z‖ = 1 from h,one_smul]

theorem coneStd (z : ℂ) (n : z ≠ 0) : cone standard z = standard z := by
  apply Prod.ext
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr n) z
  exact smul_zero _

theorem make {r : ℝ} (p : r ∈ Ioo (0:ℝ) 1) (sm : SmoothNear (annulus r) a)
    (inj : InjOn a (annulus r)) (imm : ∀ z ∈ annulus r, Function.Injective (fderiv ℝ a z))
    (lo : ∀ z ∈ annulus r, r < ‖z‖ → r^2 < radiusSq (a z))
    (hi : ∀ z ∈ annulus r, ‖z‖ < 1 → radiusSq (a z) < 1)
    (out : EqOn a k circle1) (ins : ∀ z ∈ circle1, a (r • z) = r • l z) :
    Direct k l r a := by
  refine ⟨⟨p,sm,inj,imm,lo,hi,out.image_eq,?_⟩,out,ins⟩
  apply EqOn.image_eq
  intro z h
  rw [zoom,inv_inv,ins _ h,inv_smul_smul₀ p.1.ne']

def clock (z : ℂ) := Real.smoothTransition (2 - 2*‖z‖)
theorem tick (z) : clock z ∈ J :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem ddir (n : z ≠ 0) : ContDiffAt ℝ ∞ dir z :=
  (((contDiffAt_id.norm ℂ n).inv (norm_ne_zero_iff.mpr n)).smul contDiffAt_id)

theorem dsweep (h : Run H) (n : z ≠ 0) : ContDiffAt ℝ ∞ (sweep H) z := by
  have N : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_id.norm ℂ n
  have C : ContDiffAt ℝ ∞ clock z :=
    Real.smoothTransition.contDiffAt.comp z (contDiffAt_const.sub (contDiffAt_const.mul N))
  exact N.smul ((hs (p := (clock z,dir z)) h ⟨tick z,dmem n⟩).self_of_nhds.comp z
    (C.prodMk (ddir n)))

theorem roundSweep (h : Run H) (n : z ≠ 0) : radiusSq (sweep H z) = ‖z‖^2 := by
  change radiusSq (‖z‖ • fiber H (clock z) (dir z)) = ‖z‖^2
  rw [scaleRad,show radiusSq _ = 1 from (h.2 _ (tick z)).round (dmem n),mul_one]

theorem injectSweep (h : Run H) {w} (n : z ≠ 0) (m : w ≠ 0)
    (e : sweep H z = sweep H w) : z = w := by
  have u := roundSweep h n
  rw [e,roundSweep h m] at u
  have t : ‖z‖ = ‖w‖ := by nlinarith [norm_pos_iff.mpr n,norm_pos_iff.mpr m]
  unfold sweep at e
  rw [t] at e
  have d := (h.2 _ (tick w)).injective (dmem n) (dmem m) (nz (norm_ne_zero_iff.mpr m) e)
  unfold dir at d
  rw [t] at d
  exact nz (inv_ne_zero (norm_ne_zero_iff.mpr m)) d

theorem dsRad (h : Run H) (n : z ≠ 0) :
    fderiv ℝ radiusSq (sweep H z) (fderiv ℝ (sweep H) z z) = 2*‖z‖^2 ∧
    fderiv ℝ radiusSq (sweep H z) (fderiv ℝ (sweep H) z (I*z)) = 0 := by
  have en : radiusSq ∘ sweep H =ᶠ[𝓝 z] normSq := by
    filter_upwards [eventually_ne_nhds n] with y hy
    exact (roundSweep h hy).trans (normSq_eq_norm_sq _).symm
  have Q := ((rsmooth.differentiable (by simp) (sweep H z)).hasFDerivAt.comp z
    ((dsweep h n).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [en.fderiv_eq] at Q
  have R := Complex.reCLM.hasFDerivAt (x := z)
  have J := Complex.imCLM.hasFDerivAt (x := z)
  have P := ((R.mul R).add (J.mul J)).fderiv
  rw [← normSq_eq_norm_sq]
  change fderiv ℝ normSq z = _ at P
  rw [Q] at P
  constructor
  · refine (DFunLike.congr_fun P z).trans ?_
    simp [normSq_apply,smul_eq_mul]; ring
  refine (DFunLike.congr_fun P (I*z)).trans ?_
  simp [smul_eq_mul]; ring

theorem dsAngle (h : Run H) (n : z ≠ 0) : fderiv ℝ (sweep H) z (I*z) ≠ 0 := by
  let K := fiber H (clock z)
  have k : Knot K := h.2 _ (tick z)
  let path := fun t => wheel t*z
  have D : HasDerivAt path (I*z) 0 := by
    simpa [path,wheel] using! (wheel_deriv 0).mul_const z
  have e : path 0 = z := by simp [path,wheel]
  have S := ((dsweep h (show path 0 ≠ 0 by rwa [e])).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 D
  have T : HasDerivAt (sweep H ∘ path) (‖z‖ • tangent K (dir z)) 0 := by
    apply ((spin_deriv k (dmem n)).const_smul ‖z‖).congr_of_eventuallyEq
    filter_upwards with t
    have N : ‖path t‖ = ‖z‖ := by rw [show path t = wheel t*z from rfl,norm_mul,show ‖wheel t‖ = 1 from Circle.norm_coe _,one_mul]
    have a : dir (path t) = wheel t * dir z := by rw [dir,N,dir,mul_smul_comm]
    rw [Function.comp_apply,sweep,N,a]
    rfl
  have u := S.unique T
  rw [e] at u
  rw [u]
  exact smul_ne_zero (norm_ne_zero_iff.mpr n) (k.regular _ (dmem n))

theorem sweepRank (h : Run H) (n : z ≠ 0) : Function.Injective (fderiv ℝ (sweep H) z) := by
  have ker (v : ℂ) (e : fderiv ℝ (sweep H) z v = 0) : v = 0 := by
    let x := v/z
    have d : v = x.re • z + x.im • (I*z) := by
      simp only [real_smul,← mul_assoc,← add_mul,Complex.re_add_im]
      exact (div_mul_cancel₀ v n).symm
    rw [d,map_add,map_smul,map_smul] at e
    have q := congrArg (fderiv ℝ radiusSq (sweep H z)) e
    rw [map_add,map_smul,map_smul,map_zero,(dsRad h n).1,(dsRad h n).2,smul_eq_mul,
      smul_zero,add_zero] at q
    have a := (mul_eq_zero.mp q).resolve_right (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr n)))
    rw [a,zero_smul,zero_add] at e
    have b := (smul_eq_zero.mp e).resolve_right (dsAngle h n)
    rw [d,a,b,zero_smul,zero_smul,add_zero]
  intro x y e
  exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,e,sub_self]))

theorem nzA (p : 0 < r) (h : z ∈ annulus r) : z ≠ 0 :=
  norm_pos_iff.mp (p.trans_le h.1)

theorem realize (h : Run H) (p : r ∈ Ioo (0:ℝ) 1) (out : EqOn (sweep H) k circle1)
    (ins : ∀ z ∈ circle1, sweep H (r • z) = r • l z) : Direct k l r (sweep H) := by
  refine make p (ofLocal ?_) (fun _ x _ y => injectSweep h (nzA p.1 x) (nzA p.1 y))
    (fun _ x => sweepRank h (nzA p.1 x)) ?_ ?_ out ins
  · intro z hz
    exact (eventually_ne_nhds (nzA p.1 hz)).mono fun _ n => dsweep h n
  · intro z hz l
    rw [roundSweep h (nzA p.1 hz)]
    nlinarith [p.1]
  intro z hz l
  rw [roundSweep h (nzA p.1 hz)]
  nlinarith [norm_nonneg z]

theorem track : Track_Stmt := by
  intro k l K i
  obtain ⟨H,sm,f,g,j⟩ := (Frontier.RudolphAmbient.compare _ _ K).2.mp i
  have p : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  refine ⟨_,_,realize (H := H) ⟨sm,f⟩ p ?_ ?_⟩
  · intro z hz
    rw [sweep,dc hz,show ‖z‖ = 1 from hz,one_smul]
    norm_num
    exact g z hz
  intro z hz
  rw [sweep,dirScale p.1,normS p.1,dc hz,show ‖z‖ = 1 from hz]
  norm_num
  rw [j z hz]

theorem constant (K : Knot k) : Run (fun p => k p.2) := by
  obtain ⟨V,op,m,d⟩ := K.smooth
  exact ⟨⟨Prod.snd ⁻¹' V,op.preimage continuous_snd,fun _ h => m h.2,d.comp contDiffOn_snd
    (fun _ h => h)⟩,fun _ _ => K⟩

theorem cylinder : Cone_Stmt := by
  intro k K r p
  exact realize (constant K) p (fun _ => cunit k) (fun z h => by
    change cone k _ = _
    rw [cscale k p.1,cunit k h])

theorem outwardCone : Radius_Stmt := by
  intro k K
  refine ⟨ofLocal (fun z h => (eventually_ne_nhds (cnz h)).mono
    fun _ n => dsweep (constant K) n),fun _ h => cunit k h,?_⟩
  intro z h
  change 0 < fderiv ℝ (radiusSq ∘ sweep (fun p => k p.2)) z z
  rw [fderiv_comp _ (rsmooth.differentiable (by simp) _) ((dsweep (constant K) (cnz h)).differentiableAt
    (by simp)),ContinuousLinearMap.comp_apply,(dsRad (constant K) (cnz h)).1]
  rw [show ‖z‖ = 1 from h]
  norm_num

end Frontier.RudolphAnnulus8A
end
