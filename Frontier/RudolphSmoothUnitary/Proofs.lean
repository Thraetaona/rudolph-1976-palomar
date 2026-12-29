module

public import Frontier.RudolphSmoothUnitary.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify Frontier.RudolphSmoothGerm
namespace Frontier.RudolphSmoothUnitary

private def mat (v : E) : E →ₗ[ℂ] E where
  toFun x := (conj v.1 * x.1 + conj v.2 * x.2, v.1 * x.2 - v.2 * x.1)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring

private lemma norm_mat (v x : E) : radiusSq (mat v x) = radiusSq v * radiusSq x := by
  change radiusSq (conj v.1 * x.1 + conj v.2 * x.2, v.1 * x.2 - v.2 * x.1) = _
  simp only [radiusSq,normSq_apply,add_re,add_im,sub_re,sub_im,mul_re,mul_im,conj_re,conj_im]
  ring

private lemma pos {x : E} (h : x ≠ 0) : 0 < radiusSq x := by
  by_cases a : x.1 = 0
  · have b : x.2 ≠ 0 := fun he => h (Prod.ext a he)
    exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr b)
  exact add_pos_of_pos_of_nonneg (normSq_pos.mpr a) (normSq_nonneg _)

private def normalize (v : E) : E →ₗ[ℂ] E := (Real.sqrt (radiusSq v))⁻¹ • mat v

private lemma normed {v : E} (h : v ≠ 0) (x : E) :
    radiusSq (normalize v x) = radiusSq x := by
  have rad (a : ℝ) (y : E) : radiusSq (a • y) = a^2 * radiusSq y := by
    simp [radiusSq,normSq_eq_norm_sq,mul_pow,sq_abs,mul_add]
  change radiusSq ((Real.sqrt (radiusSq v))⁻¹ • mat v x) = _
  rw [rad,norm_mat,inv_pow,Real.sq_sqrt (pos h).le,inv_mul_cancel_left₀ (pos h).ne']

private def rot {v : E} (h : v ≠ 0) : E ≃L[ℂ] E :=
  (LinearEquiv.ofInjectiveOfFinrankEq (normalize v) (by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra nx
    have e := normed h x
    rw [hx,show radiusSq 0 = 0 by simp [radiusSq]] at e
    exact (pos nx).ne e) rfl).toContinuousLinearEquiv

private lemma tangent_map (U : E ≃L[ℂ] E) {k : Loop} (h : Knot k) {z : ℂ} (hz : z ∈ circle1) :
    tangent (U ∘ k) z = U (tangent k z) := by
  obtain ⟨_,ho,hs,hd⟩ := h.smooth
  have D := ((hd.contDiffAt (ho.mem_nhds (hs hz))).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (((U.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt).comp z D).fderiv
    (I * z)

private lemma knot (U : E ≃L[ℂ] E) (rad : ∀ x, radiusSq (U x) = radiusSq x)
    {k : Loop} (h : Knot k) : Knot (U ∘ k) := by
  refine ⟨?_,?_,fun _ hx _ hy e => h.injective hx hy (U.injective e),?_⟩
  · obtain ⟨s,ho,hs,hd⟩ := h.smooth
    exact ⟨s,ho,hs,(U.restrictScalars ℝ).contDiff.comp_contDiffOn hd⟩
  · intro z hz
    exact (rad _).trans (h.round hz)
  · intro z hz
    rw [tangent_map U h hz]
    exact fun e => h.regular _ hz (U.injective (e.trans (map_zero U).symm))

private lemma nsmooth : ContDiff ℝ ∞ normSq :=
  (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

private lemma rsmooth : ContDiff ℝ ∞ radiusSq :=
  (nsmooth.comp contDiff_fst).add (nsmooth.comp contDiff_snd)

theorem preserve (U : E ≃L[ℂ] E) (rad : ∀ x, radiusSq (U x) = radiusSq x)
    (f : E → ℂ) (s : ℝ) (k : Loop) (h : PositiveLink f s k) :
    PositiveLink (f ∘ U.symm) s (U ∘ k) := by
  have sm (x) : U (s • x) = s • U x := (U.restrictScalars ℝ).map_smul _ _
  refine ⟨knot U rad h.1,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have q : s • k z ∈ {x | radiusSq x = s^2 ∧ f x = 0} :=
        h.2.1 ▸ mem_image_of_mem _ hz
      dsimp only [Function.comp_apply]
      rw [← sm,mem_ofPred_eq,U.symm_apply_apply,rad]
      exact q
    · rintro ⟨r,fy⟩
      have q : U.symm y ∈ (fun z => s • k z) '' circle1 := by
        rw [h.2.1]
        exact ⟨(rad _).symm.trans (by rw [U.apply_symm_apply]; exact r),fy⟩
      obtain ⟨z,hz,eq⟩ := q
      exact ⟨z,hz,(sm _).symm.trans ((congrArg U eq).trans (U.apply_symm_apply y))⟩
  · intro z hz
    let V := (U.restrictScalars ℝ).toContinuousLinearMap
    have eq : radiusSq ∘ V = radiusSq := funext rad
    have chain := ((rsmooth.differentiable (by simp) (V (s • k z))).hasFDerivAt.comp
      (s • k z) V.hasFDerivAt).fderiv
    rw [eq] at chain
    have p := h.2.2 z hz
    rw [chain] at p
    rw [tangent_map _ h.1 hz,Function.comp_apply,← sm,← U.map_smul]
    exact p

private def segment (v : E) (t : ℝ) : E := ((1-t:ℝ) • (1:ℂ) + t • v.1,t • v.2)

private lemma at_zero (v : E) (x : E) : normalize (segment v 0) x = x := by
  simp [segment,normalize,mat,radiusSq]

private lemma at_one (v : E) : segment v 1 = v := by simp [segment]

private lemma segment_motion {v : E} (hn : ∀ t : ℝ, segment v t ≠ 0)
    (k : Loop) (hk : Knot k) : Track k (normalize v ∘ k) := by
  let H := fun p : ℝ × ℂ => normalize (segment v p.1) (k p.2)
  refine ⟨H,?_,fun t _ => knot (rot (hn t)) (normed (hn t)) hk,
    fun z _ => at_zero v (k z),fun z _ => ?_⟩
  · obtain ⟨u,op,sub,d⟩ := hk.smooth
    let W := (Prod.snd : ℝ × ℂ → ℂ) ⁻¹' u
    refine ⟨W,op.preimage continuous_snd,fun _ hp => sub hp.2,?_⟩
    let g := fun p : ℝ × ℂ => segment v p.1
    have gs : ContDiff ℝ ∞ g := by unfold g segment; fun_prop
    have ks : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => k p.2) W :=
      d.comp contDiff_snd.contDiffOn (fun _ hx => hx)
    have rad := rsmooth.comp gs
    have rn (p : ℝ × ℂ) (_ : p ∈ W) : radiusSq (g p) ≠ 0 := (pos (hn p.1)).ne'
    have scale := (rad.contDiffOn.sqrt rn).inv (fun p hp =>
      (Real.sqrt_pos.mpr (pos (hn p.1))).ne')
    have a := (conjCLE.contDiff.comp gs.fst).contDiffOn (s := W)
    have b := (conjCLE.contDiff.comp gs.snd).contDiffOn (s := W)
    exact scale.smul (((a.mul ks.fst).add (b.mul ks.snd)).prodMk
      ((gs.fst.contDiffOn.mul ks.snd).sub (gs.snd.contDiffOn.mul ks.fst)))
  · dsimp only [H,Function.comp_apply]
    rw [at_one]

theorem rotate : Rotate_Stmt := by
  intro v hv
  by_cases h : v.2 = 0
  · let U := ContinuousLinearEquiv.refl ℂ E
    have track (k) (hk : Knot k) : Track k (U ∘ k) := by
      obtain ⟨s,os,ss,ds⟩ := hk.smooth
      exact ⟨fun p => k p.2,
        ⟨Prod.snd ⁻¹' s,os.preimage continuous_snd,fun _ hp => ss hp.2,
          ds.comp contDiff_snd.contDiffOn (fun _ hp => hp)⟩,
        fun _ _ => hk,fun _ _ => rfl,fun _ _ => rfl⟩
    exact ⟨U,⟨fun _ => rfl,track,fun _ _ _ a => a⟩,h,fun e => hv (Prod.ext e h)⟩
  · have seg (t : ℝ) : segment v t ≠ 0 := by
      intro e
      have e₂ : t • v.2 = 0 := congrArg Prod.snd e
      have z := (smul_eq_zero.mp e₂).resolve_right h
      simp [z,segment] at e
    let U := rot hv
    have rad : ∀ x, radiusSq (U x) = radiusSq x := normed hv
    have snd : (U v).2 = 0 := by
      change (Real.sqrt (radiusSq v))⁻¹ • (v.1 * v.2 - v.2 * v.1) = 0
      rw [mul_comm,sub_self,smul_zero]
    exact ⟨U,⟨rad,segment_motion seg,preserve U rad⟩,snd,
      fun e => hv (U.injective ((show U v = 0 from Prod.ext e snd).trans (map_zero U).symm))⟩

theorem align : Align_Stmt := by
  intro f P h
  obtain ⟨W,hw,inj⟩ := h.injective
  have nonzero : ¬ ∀ᶠ u in 𝓝 (0:ℂ), P u = 0 := by
    intro q
    obtain ⟨v,hv,he,hn⟩ := ((show ∀ᶠ u in 𝓝[≠] (0:ℂ), u ∈ W from
      mem_nhdsWithin_of_mem_nhds hw).and
      ((q.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    exact hn (inj hv (mem_of_mem_nhds hw) (he.trans h.center.symm))
  obtain ⟨m,B,ba,bn,eq⟩ := h.analytic.exists_eventuallyEq_pow_smul_nonzero_iff.mpr nonzero
  have mp : 0 < m := by
    by_contra! hm
    have z := eq.self_of_nhds
    simp [Nat.eq_zero_of_le_zero hm,h.center] at z
    exact bn z.symm
  obtain ⟨U,rot,h₂,h₁⟩ := rotate (B 0) bn
  let A := U ∘ B
  let X := fun z => (A z).1
  let Y := fun z => (A z).2
  have aa : AnalyticAt ℂ A 0 := (U.toContinuousLinearMap.analyticAt _).comp ba
  have xa : AnalyticAt ℂ X 0 := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _ |>.comp aa
  have ya : AnalyticAt ℂ Y 0 := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _ |>.comp aa
  have da : AnalyticAt ℂ (dslope Y 0) 0 := by
    obtain ⟨p,hp⟩ := ya
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have form : ∀ᶠ z in 𝓝 (0:ℂ), U (P z) = param m X (dslope Y 0) z := by
    filter_upwards [eq] with z ez
    rw [ez,sub_zero,U.map_smul]
    refine Prod.ext rfl ?_
    change z^m * Y z = z^(m+1) * dslope Y 0 z
    have d := sub_smul_dslope Y 0 z
    rw [show Y 0 = 0 from h₂,sub_zero,sub_zero,smul_eq_mul] at d
    rw [pow_succ,mul_assoc,d]
  refine ⟨U,m,X,dslope Y 0,rot,⟨mp,xa,h₁,da,?_,?_,?_⟩,form⟩
  · refine ⟨W ∩ {z | U (P z) = param m X (dslope Y 0) z},inter_mem hw form,?_⟩
    intro x hx y hy e
    exact inj hx.1 hy.1 (U.injective (hx.2.trans (e.trans hy.2.symm)))
  · filter_upwards [form,h.inside] with z ez hz
    rw [Function.comp_apply,← ez,U.symm_apply_apply,hz]
  · intro V hV
    obtain ⟨r,p,onto⟩ := h.onto _ (inter_mem hV form)
    refine ⟨r,p,?_⟩
    intro x hx hfx
    have small : radiusSq (U.symm x) < r^2 := by rw [← rot.1,U.apply_symm_apply]; exact hx
    obtain ⟨w,⟨hw',ew⟩,e⟩ := onto _ small hfx
    exact ⟨w,hw',(U.apply_symm_apply x).symm.trans ((congrArg U e).trans ew)⟩

theorem recognize : Recognize_Stmt := by
  intro k f ε pos links P h
  obtain ⟨U,_,_,_,rot,G,_⟩ := align f P h
  have all : ∀ s ∈ Ioo (0:ℝ) ε, ∃ l, PositiveLink (f ∘ U.symm) s l ∧ Isotopic l k := by
    intro s hs
    obtain ⟨l,hl,hi⟩ := links s hs
    exact ⟨_,rot.2.2 f s l hl,.trans _ _ _ (.symm _ _ (.rel _ _ (rot.2.1 _ hl.1))) hi⟩
  exact ⟨_,RudolphSmoothGerm.recognize _ _ _ pos all _ _ _ G⟩

end Frontier.RudolphSmoothUnitary
end
