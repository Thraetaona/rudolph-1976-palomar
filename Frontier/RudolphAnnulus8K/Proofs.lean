module

public import Frontier.RudolphAnnulus8K.Statements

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G Frontier.RudolphAnnulus8H Frontier.RudolphAnnulus8I Frontier.RudolphAnnulus8J
namespace Frontier.RudolphAnnulus8K

variable {r t : ℝ} {x : E} {z : ℂ} {p : ℝ × ℝ}

theorem in0 (r : ℝ) : clockIn r 0 = r := by simp [clockIn]
theorem in1 (r : ℝ) : clockIn r 1 = 1 := by simp [clockIn]
theorem inverseIn (q : r ∈ Ioo (0:ℝ) 1) (t : ℝ) : clockOut r (clockIn r t) = t := by
  rw [clockOut,clockIn,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr q.2).ne']

theorem inverseOut (q : r ∈ Ioo (0:ℝ) 1) (u : ℝ) : clockIn r (clockOut r u) = u := by
  rw [clockIn,clockOut,mul_div_cancel₀ _ (sub_pos.mpr q.2).ne',add_sub_cancel]

theorem cin (q : r ∈ Ioo (0:ℝ) 1) (j : t ∈ J) :
    clockIn r t ∈ Icc r 1 ∧ (0 < t ↔ r < clockIn r t) ∧ (t < 1 ↔ clockIn r t < 1) := by
  have f : StrictMono (clockIn r) := fun _ _ h => add_lt_add_right
    (mul_lt_mul_of_pos_left h (sub_pos.mpr q.2)) _
  have a := f.monotone j.1
  have b := f.monotone j.2
  have c := f.lt_iff_lt (a := 0) (b := t)
  have d := f.lt_iff_lt (a := t) (b := 1)
  rw [in0] at a c
  rw [in1] at b d
  exact ⟨⟨a,b⟩,c.symm,d.symm⟩

theorem posIn (q : r ∈ Ioo (0:ℝ) 1) (j : t ∈ J) : 0 < clockIn r t :=
  q.1.trans_le (cin q j).1.1

theorem cout (q : r ∈ Ioo (0:ℝ) 1) {t : ℝ} (h : t ∈ Icc r 1) : clockOut r t ∈ J := by
  have m := sub_pos.mpr q.2
  exact ⟨div_nonneg (sub_nonneg.mpr h.1) m.le,
    (div_le_one m).mpr (by linarith [h.2])⟩

theorem psi (q : r ∈ Ioo (0:ℝ) 1) {p} (h : p ∈ Cylinder) :
    ‖pushIn r p‖ = clockIn r p.1 := by
  rw [pushIn,normS (posIn q h.1),show ‖p.2‖ = 1 from h.2,mul_one]

theorem inMem (q : r ∈ Ioo (0:ℝ) 1) {p} (h : p ∈ Cylinder) : pushIn r p ∈ annulus r := by
  rw [annulus,mem_ofPred_eq,psi q h]
  exact (cin q h.1).1

theorem outMem (q : r ∈ Ioo (0:ℝ) 1) (h : z ∈ annulus r) : pullOut r z ∈ Cylinder :=
  ⟨cout q h,dmem (nzA q.1 h)⟩

theorem pointRad (r : ℝ) (t : ℝ) (h : x ∈ sphere3) :
    radiusSq (pointIn r (t,x)) = (clockIn r t)^2 := by
  rw [pointIn,scaleRad,show radiusSq x = 1 from h,mul_one]

theorem shells : Shell_Stmt := by
  intro r q
  refine ⟨?_,?_,?_,?_⟩
  · intro p h
    rw [pullOut,psi q h,inverseIn q,pushIn,dirScale (posIn q h.1),dc h.2]
  · intro z h
    change clockIn r (clockOut r ‖z‖) • dir z = _
    rw [inverseOut q,dir,smul_inv_smul₀ (norm_ne_zero_iff.mpr (nzA q.1 h))]
  · intro t j x h
    rw [pointOut,pointRad _ _ h,Real.sqrt_sq (posIn q j).le,inverseIn q,pointIn,
      show (t,x).1 = t from rfl,inv_smul_smul₀ (posIn q j).ne']
  intro x p
  change clockIn r (clockOut r (Real.sqrt (radiusSq x))) • ((Real.sqrt (radiusSq x))⁻¹ • x) = x
  rw [inverseOut q,smul_inv_smul₀ (Real.sqrt_pos.mpr p).ne']

theorem zarc (u : ℝ) : openArc u ≠ 0 := by
  intro e
  have := congrArg Complex.re e
  simp [openArc] at this

theorem arcMem (h : z ∈ circle1) (j : p.1 ∈ J) : coordinates z p ∈ Cylinder := by
  refine ⟨j,?_⟩
  change ‖dir (openArc p.2) * z‖ = 1
  rw [norm_mul,show ‖dir _‖ = 1 from dmem (zarc p.2),show ‖z‖ = 1 from h,mul_one]

theorem coordsZero (z : ℂ) (t : ℝ) : coordinates z (t,0) = (t,z) := by
  simp [coordinates,openArc,dir]

theorem posReal (h : z ∈ circle1) (e : 0 < clockIn r p.1) :
    0 < (localMap r z p/z).re ∧ (localMap r z p/z).im / (localMap r z p/z).re = p.2 := by
  let u := clockIn r p.1 * ‖openArc p.2‖⁻¹
  have n := norm_pos_iff.mpr (zarc p.2)
  have m : 0 < u := mul_pos e (inv_pos.mpr n)
  have g : localMap r z p / z = (u:ℂ) * openArc p.2 := by
    change (clockIn r p.1 • (dir (openArc p.2) * z)) / z = _
    rw [← smul_mul_assoc,dir,smul_smul,mul_div_cancel_right₀ _ (cnz h),real_smul]
  rw [g]
  simp [openArc,m,mul_div_cancel_left₀ _ m.ne']

theorem formula (h : z ∈ circle1) (q : r ∈ Ioo (0:ℝ) 1) (e : 0 < clockIn r p.1) :
    localInv r z (localMap r z p) = p := by
  have d : ‖localMap r z p‖ = clockIn r p.1 := by
    change ‖clockIn r p.1 • (dir (openArc p.2) * z)‖ = _
    rw [normS e,norm_mul,show ‖dir _‖ = 1 from dmem (zarc p.2),show ‖z‖ = 1 from h,mul_one,mul_one]
  rw [localInv,d,inverseIn q,(posReal h e).2]

theorem pushSmooth (r : ℝ) : ContDiff ℝ ∞ (pushIn r) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).smul contDiff_snd

theorem pullSmooth (r : ℝ) (n : z ≠ 0) : ContDiffAt ℝ ∞ (pullOut r) z :=
  (((contDiffAt_id.norm ℂ n).sub contDiffAt_const).div_const _).prodMk (ddir n)

theorem enter (r : ℝ) : ContDiff ℝ ∞ (pointIn r) :=
  (contDiff_const.add (contDiff_const.mul contDiff_fst)).smul contDiff_snd

theorem leave (r : ℝ) (p : 0 < radiusSq x) : ContDiffAt ℝ ∞ (pointOut r) x := by
  have h := rsmooth.contDiffAt.sqrt p.ne'
  exact ((h.sub contDiffAt_const).div_const _).prodMk
    ((h.inv (Real.sqrt_pos.mpr p).ne').smul contDiffAt_id)

theorem coordsD (z : ℂ) : ContDiff ℝ ∞ (coordinates z) := by
  have d : ContDiff ℝ ∞ openArc :=
    contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)
  have e : ContDiff ℝ ∞ (dir ∘ openArc) :=
    contDiff_iff_contDiffAt.mpr fun t => (ddir (zarc t)).comp t d.contDiffAt
  exact contDiff_fst.prodMk ((e.comp contDiff_snd).mul contDiff_const)

theorem bijective : Chart_Stmt := by
  intro r z p q h j
  have t := posIn q j
  have d := (pushSmooth r).comp (coordsD z)
  have n := nzA q.1 (inMem q (arcMem h j))
  have s : DifferentiableAt ℝ (localInv r z) (localMap r z p) := by
    have a : ContDiffAt ℝ ∞ (fun y : ℂ => y/z) (localMap r z p) := contDiffAt_id.div_const _
    exact (((pullSmooth r n).fst).prodMk
      ((imCLM.contDiff.contDiffAt.comp _ a).div (reCLM.contDiff.contDiffAt.comp _ a)
        (posReal h t).1.ne')).differentiableAt (by simp)
  have E : localInv r z ∘ localMap r z =ᶠ[𝓝 p] id := by
    have c : Continuous (fun y : ℝ × ℝ => clockIn r y.1) := by unfold clockIn; fun_prop
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds t)] with y hy
    exact formula h q hy
  have u := fderiv_comp p s (d.differentiable (by simp) p)
  rw [E.fderiv_eq,fderiv_id] at u
  have i : Function.Injective (fderiv ℝ (localMap r z) p) :=
    Function.LeftInverse.injective (g := fderiv ℝ (localInv r z) (localMap r z p))
      (fun v => DFunLike.congr_fun u.symm v)
  have f : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod,Complex.finrank_real_complex]
  exact ⟨formula h q t,(LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ (localMap r z) p).toLinearMap i f).bijective⟩

end Frontier.RudolphAnnulus8K
end
