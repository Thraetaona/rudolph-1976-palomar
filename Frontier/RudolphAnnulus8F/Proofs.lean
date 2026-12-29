module

public import Frontier.RudolphAnnulus8F.Statements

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E
namespace Frontier.RudolphAnnulus8F

variable {x y : E} {w z : ℂ} {a : Loop}

theorem mag (x : E) : (radiusSq x : ℂ) = x.1*conj x.1+x.2*conj x.2 := by
  rw [mul_conj,mul_conj,← ofReal_add]
  rfl

theorem readout (p : 0 < radiusSq x) (u v : ℂ) :
    along x ((radiusSq x)⁻¹ • emit x u v) = u ∧
    across x ((radiusSq x)⁻¹ • emit x u v) = v := by
  have e : ((radiusSq x : ℂ))⁻¹ * (x.1*conj x.1+x.2*conj x.2) = 1 :=
    by rw [← mag,inv_mul_cancel₀ (ofReal_ne_zero.mpr p.ne')]
  simp only [along,across,emit,Prod.smul_fst,Prod.smul_snd,real_smul,ofReal_inv]
  constructor
  · linear_combination u*e
  linear_combination v*e

theorem rebuild (p : 0 < radiusSq x) (y : E) :
    (radiusSq x)⁻¹ • emit x (along x y) (across x y) = y := by
  have e : ((radiusSq x : ℂ))⁻¹ * (x.1*conj x.1+x.2*conj x.2) = 1 :=
    by rw [← mag,inv_mul_cancel₀ (ofReal_ne_zero.mpr p.ne')]
  apply Prod.ext <;> simp only [along,across,emit,Prod.smul_fst,Prod.smul_snd,real_smul,ofReal_inv]
  · linear_combination y.1*e
  linear_combination y.2*e

theorem span : Span_Stmt := by
  intro x y w p n m b c d e
  have M := readout p (tilt x y w d * I) (second x y w d)
  have i : along x (b • x + c • y + normal2 x y w d) =
      (b:ℂ)*(radiusSq x:ℂ) + (c:ℂ)*along x y + along x (normal2 x y w d) := by
    simp only [along,mag,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,real_smul]; ring
  have u : across x (b • x + c • y + normal2 x y w d) =
      (c:ℂ)*across x y + across x (normal2 x y w d) := by
    simp only [across,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,real_smul]; ring
  rw [e,normal2,M.1] at i
  rw [e,normal2,M.2] at u
  have im : c * vertical x y + tilt x y w d = 0 := by
    simpa [vertical,along,mul_im] using congrArg Complex.im i.symm
  have cr : (c:ℂ)*across x y + second x y w d = 0 := by
    simpa [across] using u.symm
  have im' := congrArg Complex.ofReal im
  simp only [ofReal_add,ofReal_mul,ofReal_zero] at im'
  have diff : miss x y w * ((c:ℂ) - d/w) = 0 := by
    unfold second miss at cr
    unfold miss
    linear_combination cr - w*im'
  have bx := (sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left m)).symm
  unfold tilt at im
  rw [bx,ofReal_re] at im
  have hc : c = 0 := by linarith
  have hd : d = 0 := by
    rw [hc,ofReal_zero] at bx
    exact (div_eq_zero_iff.mp bx).resolve_right n
  rw [hc,hd] at i
  have v : b*radiusSq x = 0 := by simpa [along,tilt] using congrArg Complex.re i.symm
  exact ⟨(mul_eq_zero.mp v).resolve_right p.ne',hc,hd⟩

theorem idle : Idle_Stmt := by
  intro w n d
  have s : second (standard 1) (standard I) w d = d := by
    simp [second,miss,tilt,across,standard,mul_div_cancel₀ _ n,vertical,along]
  rw [normal2,s]
  simp [standard,tilt,vertical,along,radiusSq,emit]

theorem radpos (h : Function.Injective (fderiv ℝ a z)) : 0 < radiusSq (X a z) := by
  by_contra! c
  have e : X a z = 0 := by
    apply Prod.ext
    · exact normSq_eq_zero.mp (le_antisymm
        (le_trans (le_add_of_nonneg_right (normSq_nonneg _)) c) (normSq_nonneg _))
    exact normSq_eq_zero.mp (le_antisymm
      (le_trans (le_add_of_nonneg_left (normSq_nonneg _)) c) (normSq_nonneg _))
  exact one_ne_zero (h (e.trans (map_zero _).symm))

theorem nonzero (h : Function.Injective (fderiv ℝ a z))
    (e : vertical (X a z) (Y a z) = 0) : across (X a z) (Y a z) ≠ 0 := by
  intro u
  let x := X a z
  let y := Y a z
  let c := (along x y).re
  have v : (c:ℂ) = along x y := by
    have r : (along x y).im = 0 := e
    simpa [r,c] using (along x y).re_add_im
  have m := rebuild (radpos h) (Y a z)
  rw [u,← v] at m
  have j : emit x c 0 = c • x := by apply Prod.ext <;> simp [emit,real_smul,mul_comm]
  rw [j,smul_smul] at m
  have t : fderiv ℝ a z (((radiusSq x)⁻¹*c) • (1:ℂ)) = fderiv ℝ a z I := by
    rw [map_smul];exact m
  have bad := congrArg Complex.im (h t)
  simp at bad

theorem rayNorm {t : ℝ} (p : 0 < t) : ‖ray t‖ = t := by simp [ray,abs_of_pos p]

theorem rayMem {r t : ℝ} (p : 0 < r) (h : t ∈ Icc r 1) : ray t ∈ annulus r := by
  rw [annulus,mem_ofPred_eq,rayNorm (p.trans_le h.1)]
  exact h

theorem dXY (h : ContDiffAt ℝ ∞ a z) :
    ContDiffAt ℝ ∞ (X a) z ∧ ContDiffAt ℝ ∞ (Y a) z :=
  ⟨(h.fderiv_right (by simp)).clm_apply contDiffAt_const,
   (h.fderiv_right (by simp)).clm_apply contDiffAt_const⟩

theorem coeff (h : ContDiffAt ℝ ∞ a z) :
    ContDiffAt ℝ ∞ (fun p => vertical (X a p) (Y a p)) z ∧
    ContDiffAt ℝ ∞ (fun p => across (X a p) (Y a p)) z := by
  obtain ⟨f,g⟩ := dXY h
  exact ⟨imCLM.contDiff.contDiffAt.comp z
    ((g.fst.mul (conjCLE.contDiff.contDiffAt.comp z f.fst)).add
      (g.snd.mul (conjCLE.contDiff.contDiffAt.comp z f.snd))),
    (f.fst.mul g.snd).sub (f.snd.mul g.fst)⟩

theorem choose : Choice_Stmt := by
  intro k l a r H
  let u := fun t => vertical (X a (ray t)) (Y a (ray t))
  let v := fun t => across (X a (ray t)) (Y a (ray t))
  let D := {t | t ∈ Icc r 1 ∧ u t ≠ 0}
  let f := fun t => v t / (u t : ℂ)
  have d : DifferentiableOn ℝ f D := by
    intro t ht
    obtain ⟨a',b⟩ := coeff (localD H.1.smooth (rayMem H.1.range.1 ht.1)).self_of_nhds
    have dt : DifferentiableAt ℝ ray t := differentiableAt_id.smul_const _
    have du : DifferentiableAt ℝ u t := (a'.differentiableAt (by simp)).comp t dt
    have dv : DifferentiableAt ℝ v t := (b.differentiableAt (by simp)).comp t dt
    exact (dv.div (ofRealCLM.differentiableAt.comp t du)
      (show (u t : ℂ) ≠ 0 from ofReal_ne_zero.mpr ht.2)).differentiableWithinAt
  have small : dimH (f '' D) ≤ 1 := by
    refine d.dimH_image_le.trans ((dimH_mono (subset_univ D)).trans ?_)
    simp [Real.dimH_univ_eq_finrank]
  obtain ⟨w,hw⟩ : ∃ w, w ∉ f '' D ∪ {0} := by
    by_contra! q
    have t : dimH (univ : Set ℂ) ≤ 1 := by
      rw [← eq_univ_of_forall q,dimH_union,dimH_singleton]
      exact max_le small (by simp)
    rw [Real.dimH_univ_eq_finrank,Complex.finrank_real_complex] at t
    norm_num at t
  refine ⟨w,fun h => hw (.inr h),?_⟩
  intro t ht h0
  have e : v t = w * u t := sub_eq_zero.mp h0
  have n : u t ≠ 0 := by
    intro hu
    have hv : v t = 0 := by simpa [hu] using e
    exact nonzero (H.1.immersion _ (rayMem H.1.range.1 ht)) hu hv
  exact hw (.inl ⟨t,⟨ht,n⟩,(div_eq_iff (ofReal_ne_zero.mpr n)).mpr e⟩)

end Frontier.RudolphAnnulus8F
end
