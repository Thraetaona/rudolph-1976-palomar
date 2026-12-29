module

public import Frontier.RudolphAmbientFlat.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientFlat

open scoped ComplexConjugate

-- Explicit unitary path from the earlier RudolphSmoothUnitary construction.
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


private lemma go {v : E} (h : v.2 ≠ 0) (k : Loop) (hk : Knot k) :
    Knot (normalize v ∘ k) ∧ Track k (normalize v ∘ k) := by
  have seg (t : ℝ) : segment v t ≠ 0 := by
    intro e
    have e₂ : t • v.2 = 0 := congrArg Prod.snd e
    have z := (smul_eq_zero.mp e₂).resolve_right h
    simp [z,segment] at e
  have nv : v ≠ 0 := fun e => h (congrArg Prod.snd e)
  exact ⟨knot (rot nv) (normed nv) hk,segment_motion seg k hk⟩

private lemma send (k : Loop) (hk : Knot k) (h : (k (-I)).2 ≠ 0) :
    ∃ b, Knot b ∧ Isotopic k b ∧ b (-I) = standard (-I) := by
  let x := k (-I)
  let v := (I*x.1,I*x.2)
  obtain ⟨hn,tr⟩ := go (v := v) (mul_ne_zero I_ne_zero h) k hk
  refine ⟨_,hn,.rel _ _ tr,?_⟩
  have q : radiusSq x = 1 := hk.round (by simp [circle1])
  have g : radiusSq v = 1 := by
    simpa [radiusSq,v] using q
  have g' : x.1.re*x.1.re + x.1.im*x.1.im + (x.2.re*x.2.re + x.2.im*x.2.im) = 1 := q
  change (Real.sqrt (radiusSq v))⁻¹ • mat v x = (-I,0)
  rw [g,Real.sqrt_one,inv_one,one_smul]
  change (conj (I*x.1)*x.1 + conj (I*x.2)*x.2,I*x.1*x.2 - I*x.2*x.1) = (-I,0)
  apply Prod.ext
  · apply Complex.ext
    · simp only [add_re,mul_re,conj_re,conj_im,mul_im,I_re,I_im,neg_re]; ring
    · simp only [add_im,mul_re,conj_re,conj_im,mul_im,I_re,I_im,neg_im]
      linear_combination -g'
  · dsimp only
    ring

theorem pole : Pole_Stmt := by
  intro k hk
  by_cases h : (k (-I)).2 = 0
  · obtain ⟨hn,tr⟩ := go (v := ((0,1):E)) one_ne_zero k hk
    have n : (k (-I)).1 ≠ 0 := by
      intro eq
      have r : radiusSq (k (-I)) = 1 := hk.round (by simp [circle1])
      simp [radiusSq,h,eq] at r
    obtain ⟨b,hb,i,eb⟩ := send _ hn (by simp [normalize,mat,radiusSq,n])
    exact ⟨b,hb,.trans _ _ _ (.rel _ _ tr) i,eb⟩
  · exact send k hk h

open Frontier.RudolphAmbientArc

private def south (t : ℝ) : ℂ := t - Real.sqrt (1-t^2) * I

private lemma start : south 0 = -I := by simp [south]

private lemma vel : HasDerivAt south 1 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have sq := d.pow 2
  have q := ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub sq).sqrt (by simp)
  simpa [south,Pi.sub_def,Pi.pow_def] using! d.ofReal_comp.sub (q.ofReal_comp.mul_const I)

private lemma interval : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ south t ∧ south t ∈ circle1 := by
  have f : ContDiff ℝ ∞ (fun t : ℝ => 1 - t^2) := by fun_prop
  filter_upwards [f.continuous.continuousAt.eventually (lt_mem_nhds
    (show 0 < 1 - (0:ℝ)^2 by norm_num))] with t ht
  change 0 < 1-t^2 at ht
  constructor
  · exact ofRealCLM.contDiff.contDiffAt.sub ((ofRealCLM.contDiff.contDiffAt.comp t
      (f.contDiffAt.sqrt ht.ne')).mul contDiffAt_const)
  · have q : normSq (south t) = 1 := by
      simp [normSq_apply,south]
      nlinarith [Real.sq_sqrt ht.le]
    rw [normSq_eq_norm_sq] at q
    change ‖south t‖ = 1
    nlinarith [norm_nonneg (south t)]

private lemma reader : ∀ᶠ z in 𝓝 (-I), z ∈ circle1 → south z.re = z := by
  filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds
    (show (-I).im < 0 by simp))] with z hz
  intro m
  have q : z.re*z.re + z.im*z.im = 1 := (normSq_apply _).symm.trans
    (by rw [normSq_eq_norm_sq,show ‖z‖ = 1 from m,one_pow])
  have eq : Real.sqrt (1-z.re^2) = -z.im := by
    rw [show 1-z.re^2 = z.im^2 by nlinarith,Real.sqrt_sq_eq_abs,abs_of_neg hz]
  rw [south,eq,ofReal_neg,neg_mul,sub_neg_eq_add,re_add_im]

private lemma gr {k : Loop} (hk : Knot k) : Germ (k ∘ south) := by
  obtain ⟨_,op,sub,sm⟩ := hk.smooth
  constructor
  · filter_upwards [interval] with s hs
    exact ⟨(sm.contDiffAt (op.mem_nhds (sub hs.2))).comp s hs.1,hk.round hs.2⟩
  · have m : south 0 ∈ circle1 := interval.self_of_nhds.2
    have d := (sm.contDiffAt (op.mem_nhds (sub m))).differentiableAt (by simp)
    rw [(d.hasFDerivAt.comp_hasDerivAt 0 vel).deriv]
    have q := hk.regular _ m
    rw [tangent,start,mul_neg,I_mul_I,neg_neg] at q
    rwa [start]

theorem flat : Flat_Stmt := by
  intro k hk
  obtain ⟨b,hb,ib,sb⟩ := pole k hk
  have hs : Germ (standard ∘ south) := by
    constructor
    · filter_upwards [interval] with s h
      exact ⟨h.1.prodMk contDiffAt_const,by
        simp [sphere3,radiusSq,standard,normSq_eq_norm_sq,show ‖south s‖ = 1 from h.2]⟩
    · have hd := (hasFDerivAt_id (𝕜 := ℝ) (south 0)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) (south 0))
      have d : HasDerivAt (standard ∘ south) (1,0) 0 := hd.comp_hasDerivAt 0 vel
      rw [d.deriv]
      exact fun e => one_ne_zero (congrArg Prod.fst e)
  obtain ⟨F,G,m,arc⟩ := same _ _ (gr hb) hs (by simp [start,sb])
  have i : Isotopic b (RudolphAmbient.atTime F 1 ∘ b) :=
    ((RudolphAmbient.compare b _ hb).1).mpr ⟨F,G,m,fun _ _ => rfl⟩
  refine ⟨_,RudolphAmbient.knot m.1 1 hb,.trans _ _ _ ib i,?_⟩
  have re : Tendsto Complex.re (𝓝 (-I)) (𝓝 0) := by
    simpa using (continuous_re.tendsto (-I))
  filter_upwards [reader,re.eventually arc] with z hz eq
  intro m
  simp only [Function.comp_apply,hz m] at eq
  exact eq

end Frontier.RudolphAmbientFlat
end
