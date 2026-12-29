module

public import Frontier.RudolphClassical7Mirror.Statements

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Corner Frontier.RudolphClassical7Triple
namespace Frontier.RudolphClassical7Mirror

theorem both : ContDiff ℝ ∞ (fun p : ℝ × E => turnIm p.1 p.2) := by
  have aux {f g : ℝ × E → ℝ} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun x : ℝ × E => (⟨f x,g x⟩ : ℂ)) := by
    have e : (fun x : ℝ × E => (⟨f x,g x⟩ : ℂ)) =
        fun x => (f x : ℂ) + g x*I := by funext x; apply Complex.ext <;> simp
    rw [e]
    exact (ofRealCLM.contDiff.comp a).add ((ofRealCLM.contDiff.comp b).mul contDiff_const)
  have c := (Real.contDiff_cos (n := ∞)).comp (contDiff_fst (F := E))
  have s := (Real.contDiff_sin (n := ∞)).comp (contDiff_fst (F := E))
  have a : ContDiff ℝ ∞ (fun x : ℝ × E => x.2.1.im) := imCLM.contDiff.comp contDiff_snd.fst
  have b : ContDiff ℝ ∞ (fun x : ℝ × E => x.2.2.im) := imCLM.contDiff.comp contDiff_snd.snd
  exact (aux (reCLM.contDiff.comp contDiff_snd.fst) ((c.mul a).sub (s.mul b))).prodMk
    (aux (reCLM.contDiff.comp contDiff_snd.snd) ((s.mul a).add (c.mul b)))

theorem reverse (t : ℝ) (x : E) : turnIm (-t) (turnIm t x) = x := by
  apply Prod.ext <;> apply Complex.ext <;> simp only [turnIm,Real.cos_neg,Real.sin_neg]
  · linear_combination x.1.im * Real.sin_sq_add_cos_sq t
  · linear_combination x.2.im * Real.sin_sq_add_cos_sq t

theorem spinK {k} (h : Knot k) (t : ℝ) : Knot (turnIm t ∘ k) := by
  have d (r : ℝ) : ContDiff ℝ ∞ (turnIm r) := both.comp (contDiff_const.prodMk contDiff_id)
  have inj : Function.LeftInverse (turnIm (-t)) (turnIm t) := reverse t
  refine ⟨?_,?_,inj.injective.injOn.comp h.injective (mapsTo_univ _ _),?_⟩
  · obtain ⟨_,op,sub,c⟩ := h.smooth
    exact ⟨_,op,sub,(d t).comp_contDiffOn c⟩
  · intro z hz
    change radiusSq (turnIm t (k z)) = 1
    rw [← show radiusSq (k z) = 1 from h.round hz]
    simp only [turnIm,radiusSq,normSq_apply]
    linear_combination ((k z).1.im^2 + (k z).2.im^2) * Real.sin_sq_add_cos_sq t
  intro z hz
  have D := ((d (-t)).differentiable (by simp) (turnIm t (k z))).hasFDerivAt.comp _
    ((d t).differentiable (by simp) (k z)).hasFDerivAt
  rw [show turnIm (-t) ∘ turnIm t = id from funext inj] at D
  have i : Function.Injective (fderiv ℝ (turnIm t) (k z)) :=
    Function.LeftInverse.injective (g := fderiv ℝ (turnIm (-t)) (turnIm t (k z)))
      (fun v => DFunLike.congr_fun (D.unique (hasFDerivAt_id (k z))) v)
  rw [tangent,fderiv_comp _ ((d t).differentiable (by simp) (k z))
    ((ksmooth h hz).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
  exact (map_ne_zero_iff _ i).mpr (h.regular _ hz)

set_option maxHeartbeats 800000 in
theorem rotateBoth : Rotate_Stmt := by
  intro k h
  have q := inverse_laws.2.1 _ h
  have a : turnIm Real.pi ∘ inverse k = echo k := by
    funext z; apply Prod.ext <;> apply Complex.ext <;> simp [turnIm,inverse,echo]
  have t : Knot (echo k) := a ▸ spinK q Real.pi
  obtain ⟨U,u,s,d⟩ := q.smooth
  let V := (Prod.snd : ℝ × ℂ → ℂ) ⁻¹' U
  have c : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => inverse k p.2) V :=
    d.comp contDiff_snd.contDiffOn (fun _ r => r)
  refine ⟨t,fun p => turnIm (Real.pi*p.1) (inverse k p.2),
    ⟨V,u.preimage continuous_snd,fun _ r => s r.2,
      both.comp_contDiffOn ((contDiffOn_const.mul contDiff_fst.contDiffOn).prodMk c)⟩,
    fun t _ => spinK q (Real.pi*t),?_,?_⟩
  · intro z _
    ext <;> simp [turnIm]
  intro z _
  simpa only [Function.comp_apply,mul_one] using congrFun a z

theorem half : Half_Stmt := by
  intro k h
  have L : Lower (echo k) := by
    have K := (rotateBoth h.1).1
    obtain ⟨_,p,r,a,f⟩ := h
    have c (z) (m : z ∈ circle1) : conj z ∈ circle1 := by
      simpa [circle1] using m
    refine ⟨K,?_,r,a,?_⟩
    · intro z hz l
      simpa [echo] using p _ (c z hz) (by simp [l])
    intro z hz l
    simp [echo,f _ (c z hz) (by simp; linarith),standard]
  exact ⟨L,glued h L⟩

end Frontier.RudolphClassical7Mirror
end

