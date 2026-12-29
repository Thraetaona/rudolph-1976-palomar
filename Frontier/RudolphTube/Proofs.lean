module

public import Frontier.RudolphTube.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTube
open Frontier.RudolphSmooth Frontier.RudolphZZNeat Set Filter Complex
open scoped Topology ContDiff NNReal
noncomputable section
private lemma nsmooth : ContDiff ℝ ∞ normSq :=
  (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

private lemma rsmooth : ContDiff ℝ ∞ radiusSq :=
  (nsmooth.comp contDiff_fst).add (nsmooth.comp contDiff_snd)

private lemma disk_smooth {k d : Loop} (h : Disk k d) {z : ℂ} (hz : z ∈ disk2) :
    ContDiffAt ℝ ∞ d z := by
  obtain ⟨_, ho, hs, hd⟩ := h.smooth
  exact hd.contDiffAt (ho.mem_nhds (hs hz))

private lemma compact : IsCompact disk2 := by
  simpa [disk2, Metric.closedBall] using isCompact_closedBall (0 : ℂ) 1

private lemma outside {k d : Loop} (h : Neat k d) {z : ℂ} (hz : z ∈ circle1) :
    ∀ᶠ w in 𝓝 z, d w ∈ ball4 → w ∈ disk2 := by
  let g := radiusSq ∘ d
  let D := fderiv ℝ g z
  have h0 : ‖z‖ = 1 := hz
  have pos : 0 < D z := h.2 z hz
  let c : ℝ≥0 := ⟨D z/2,(half_pos pos).le⟩
  have gs : ContDiffAt ℝ ∞ g z :=
    rsmooth.contDiffAt.comp z (disk_smooth h.1 (le_of_eq hz))
  obtain ⟨s,hs,ap⟩ := (gs.hasStrictFDerivAt_fderiv (by simp)).approximates_deriv_on_nhds
      (c := c) (Or.inr (half_pos pos))
  let b := fun w : ℂ => ‖w‖⁻¹ • w
  have b0 : b z = z := by simp [b,h0]
  have bc : ContinuousAt b z :=
    (continuous_norm.continuousAt.inv₀ (by rw [h0]; exact one_ne_zero)).smul continuousAt_id
  have bh : ∀ᶠ w in 𝓝 z, (c:ℝ) < D (b w) :=
    (D.continuous.continuousAt.comp bc).eventually (lt_mem_nhds (by rw [Function.comp_apply,b0]; exact half_lt_self pos))
  have bs : ∀ᶠ w in 𝓝 z, b w ∈ s := bc.preimage_mem_nhds (by rw [b0]; exact hs)
  filter_upwards [hs,bh,bs] with w hw hd hb
  intro hi
  by_contra hn
  have lt : 1 < ‖w‖ := lt_of_not_ge hn
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans lt
  have hbn : ‖b w‖ = 1 := by
    rw [show b w = ‖w‖⁻¹ • w from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw0),
      inv_mul_cancel₀ hw0.ne']
  have gb : g (b w) = 1 := (h.1.proper _ (le_of_eq hbn)).mpr hbn
  have gw : g w ≤ 1 := hi
  have dif : w - b w = (‖w‖ - 1) • b w := by
    rw [sub_smul,one_smul,show ‖w‖ • b w = w by
      dsimp only [b]; rw [smul_smul,mul_inv_cancel₀ hw0.ne',one_smul]]
  have bound : ‖g w - g (b w) - D (w-b w)‖ ≤ (c:ℝ) * ‖w-b w‖ := ap w hw _ hb
  rw [gb,dif,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,hbn,mul_one,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr lt)] at bound
  nlinarith [(abs_le.mp bound).1, mul_lt_mul_of_pos_left hd (sub_pos.mpr lt)]


variable {k d : Loop} {B : ℂ → ℂ →L[ℝ] E} {z : ℂ}
private def tangentV (d : Loop) (z : ℂ) := fderiv ℝ d z z
private def raw (d : Loop) (B : ℂ → ℂ →L[ℝ] E) (p : E) := d p.1 + B p.1 p.2
private def slope (d : Loop) (B : ℂ → ℂ →L[ℝ] E) (p : E) :=
  fderiv ℝ radiusSq (raw d B p) (tangentV d p.1)
private def diff (d : Loop) (B : ℂ → ℂ →L[ℝ] E) (p : E) :=
  radiusSq (raw d B p) - radiusSq (d p.1)
private def glue (d : Loop) (B : ℂ → ℂ →L[ℝ] E) (p : E) :=
  1 - normSq p.1 - slope d B p
private def disc (d : Loop) (B : ℂ → ℂ →L[ℝ] E) (p : E) :=
  slope d B p ^ 2 - 4 * radiusSq (tangentV d p.1) * diff d B p + expNegInvGlue (glue d B p)
private def shift (d : Loop) (B : ℂ → ℂ →L[ℝ] E) (p : E) :=
  -2 * diff d B p / (slope d B p + Real.sqrt (disc d B p))
private def tubeMap (d : Loop) (B : ℂ → ℂ →L[ℝ] E) (p : E) :=
  raw d B p + shift d B p • tangentV d p.1

private lemma origin (d : Loop) (B : ℂ → ℂ →L[ℝ] E) (z : ℂ) :
    shift d B (z,0) = 0 ∧ tubeMap d B (z,0) = d z := by
  simp [tubeMap,shift,diff,raw]

private lemma slope0 (h : Disk k d) (hz : z ∈ disk2) :
    slope d B (z,0) = outward d z := by
  have eq := (rsmooth.differentiable (by simp) (d z)).hasFDerivAt.comp z
    ((disk_smooth h hz).differentiableAt (by simp)).hasFDerivAt
  simp [outward,eq.fderiv,slope,raw,tangentV]

private lemma regular (h : Neat k d) (hz : z ∈ disk2) :
    0 < disc d B (z,0) ∧ 0 < slope d B (z,0) + Real.sqrt (disc d B (z,0)) := by
  have f : diff d B (z,0) = 0 := by simp [diff,raw]
  have e : disc d B (z,0) = slope d B (z,0)^2 + expNegInvGlue (glue d B (z,0)) := by
    rw [disc,f,mul_zero,sub_zero]
  rw [e]
  by_cases hp : 0 < slope d B (z,0)
  · exact ⟨add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (expNegInvGlue.nonneg _),
      add_pos_of_pos_of_nonneg hp (Real.sqrt_nonneg _)⟩
  have lt : ‖z‖ < 1 := lt_of_le_of_ne hz fun he => hp ((slope0 h.1 hz).symm ▸ h.2 z he)
  have g : 0 < glue d B (z,0) := by
    simp only [glue,normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have pg := expNegInvGlue.pos_of_pos g
  refine ⟨add_pos_of_nonneg_of_pos (sq_nonneg _) pg,?_⟩
  nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg (slope d B (z,0))) pg.le),
    Real.sqrt_nonneg (slope d B (z,0)^2 + expNegInvGlue (glue d B (z,0)))]

private lemma smooth (h : Neat k d) (hz : z ∈ disk2) (hb : ContDiffAt ℝ ∞ B z) :
    ContDiffAt ℝ ∞ (tubeMap d B) (z,0) ∧ ContDiffAt ℝ ∞ (shift d B) (z,0) ∧
      ContDiffAt ℝ ∞ (disc d B) (z,0) ∧ ContDiffAt ℝ ∞ (glue d B) (z,0) ∧
      ContDiffAt ℝ ∞ (slope d B) (z,0) := by
  have hd := disk_smooth h.1 hz
  have a : ContDiffAt ℝ ∞ (fun p : E => d p.1) (z,0) := hd.comp _ contDiffAt_fst
  have b : ContDiffAt ℝ ∞ (raw d B) (z,0) :=
    a.add ((hb.comp (z,0) contDiffAt_fst).clm_apply contDiffAt_snd)
  have v : ContDiffAt ℝ ∞ (fun p : E => tangentV d p.1) (z,0) :=
    (show ContDiffAt ℝ ∞ (tangentV d) z from (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_id).comp (z,0) contDiffAt_fst
  have s : ContDiffAt ℝ ∞ (slope d B) (z,0) :=
    (((rsmooth.contDiffAt (x := raw d B (z,0))).fderiv_right (m := ∞) (by simp)).comp _ b).clm_apply v
  have g : ContDiffAt ℝ ∞ (glue d B) (z,0) :=
    (contDiffAt_const.sub ((nsmooth.comp contDiff_fst).contDiffAt)).sub s
  have df : ContDiffAt ℝ ∞ (diff d B) (z,0) :=
    (rsmooth.contDiffAt.comp _ b).sub (rsmooth.contDiffAt.comp _ a)
  have j : ContDiffAt ℝ ∞ (disc d B) (z,0) :=
    ((s.pow 2).sub ((contDiffAt_const.mul (rsmooth.contDiffAt.comp _ v)).mul df)).add
      (expNegInvGlue.contDiff.contDiffAt.comp _ g)
  have rp := regular (B := B) h hz
  have t : ContDiffAt ℝ ∞ (shift d B) (z,0) :=
    (contDiffAt_const.mul df).div (s.add (j.sqrt rp.1.ne')) rp.2.ne'
  exact ⟨b.add (t.smul v),t,j,g,s⟩

private lemma inj (h : Neat k d) (hz : z ∈ disk2) (hb : ContDiffAt ℝ ∞ B z)
    (hi : Function.Injective (fun p : E => fderiv ℝ d z p.1 + B z p.2)) :
    Function.Injective (fderiv ℝ (tubeMap d B) (z,0)) := by
  have hd := disk_smooth h.1 hz
  have ds := ((smooth h hz hb).2.1.differentiableAt (by simp)).hasFDerivAt
  have dv : ContDiffAt ℝ ∞ (tangentV d) z :=
    (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_id
  have da := (hd.differentiableAt (by simp)).hasFDerivAt.comp ((z,0):E) (hasFDerivAt_fst (𝕜 := ℝ) (p := ((z,0):E)))
  have db := ((hb.differentiableAt (by simp)).hasFDerivAt.comp ((z,0):E)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((z,0):E)))).clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := ((z,0):E)))
  have dt := ds.smul ((dv.differentiableAt (by simp)).hasFDerivAt.comp ((z,0):E) (hasFDerivAt_fst (𝕜 := ℝ) (p := ((z,0):E))))
  let L := fderiv ℝ (shift d B) (z,0)
  have formula (p : E) : fderiv ℝ (tubeMap d B) (z,0) p =
      fderiv ℝ d z (p.1 + L p • z) + B z p.2 := by
    refine (DFunLike.congr_fun ((da.add db).add dt).fderiv p).trans ?_
    rw [map_add,map_smul]
    simp [tangentV,(origin d B z).1,L]
    abel
  have eq := (ds.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) z)))
  have van (x : ℂ) : L (x,0) = 0 := by
    have ez : (fun x : ℂ => shift d B (x,0)) = fun _ => (0:ℝ) :=
      funext fun w => (origin d B w).1
    exact DFunLike.congr_fun (eq.unique (show HasFDerivAt (fun x : ℂ => shift d B (x,0)) 0 z by
      rw [ez]; exact hasFDerivAt_const _ _)) x
  intro p q ep
  rw [formula,formula] at ep
  have e : (p.1 + L p • z,p.2) = (q.1 + L q • z,q.2) := hi ep
  have e₂ := congrArg Prod.snd e
  change p.2 = q.2 at e₂
  have eL : L p = L q := by
    apply sub_eq_zero.mp
    rw [← map_sub,show p-q = (p.1-q.1,0) from Prod.ext rfl (sub_eq_zero.mpr e₂),van]
  rw [eL] at e
  exact Prod.ext (add_right_cancel (congrArg Prod.fst e)) e₂

private lemma expansion (x v : E) (t : ℝ) :
    radiusSq (x + t • v) = radiusSq x + t * fderiv ℝ radiusSq x v + t^2 * radiusSq v := by
  have h (z w : ℂ) : normSq (z + t • w) = normSq z +
      t * fderiv ℝ normSq z w + t^2 * normSq w := by
    have a := Complex.reCLM.hasFDerivAt (x := z)
    have b := Complex.imCLM.hasFDerivAt (x := z)
    have eq : fderiv ℝ normSq z = _ := ((a.mul a).add (b.mul b)).fderiv
    rw [eq]
    simp [normSq_apply,smul_eq_mul]
    ring
  have a := (nsmooth.differentiable (by simp) x.1).hasFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have b := (nsmooth.differentiable (by simp) x.2).hasFDerivAt.comp x
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  have e : fderiv ℝ radiusSq x = _ := (a.add b).fderiv
  rw [e]
  change normSq (x.1+t • v.1) + normSq (x.2+t • v.2) = _
  rw [h,h]
  simp [radiusSq]
  ring

private lemma quadratic (a b c u : ℝ) (he : u^2 = a^2 - 4*c*b) (hn : a+u ≠ 0) :
    b + (-2*b/(a+u))*a + (-2*b/(a+u))^2*c = 0 := by
  field_simp
  linear_combination b * he

private lemma same (p : E) (hg : glue d B p ≤ 0) (hd : 0 < disc d B p)
    (hs : 0 < slope d B p) : radiusSq (tubeMap d B p) = radiusSq (d p.1) := by
  have eq : (Real.sqrt (disc d B p))^2 =
      slope d B p ^ 2 - 4 * radiusSq (tangentV d p.1) * diff d B p := by
    rw [Real.sq_sqrt hd.le,disc,expNegInvGlue.zero_of_nonpos hg,add_zero]
  have e := quadratic _ _ _ _ eq (add_pos hs (Real.sqrt_pos_of_pos hd)).ne'
  change diff d B p + shift d B p * slope d B p + shift d B p ^ 2 * radiusSq (tangentV d p.1) = 0 at e
  rw [tubeMap,expansion]
  unfold diff slope at e
  linarith only [e]

private lemma signs (h : Neat k d) (hz : z ∈ disk2) (hb : ContDiffAt ℝ ∞ B z) :
    ∀ᶠ p in 𝓝 ((z,0):E), (tubeMap d B p ∈ ball4 ↔ p.1 ∈ disk2) ∧
        (tubeMap d B p ∈ sphere3 ↔ p.1 ∈ circle1) := by
  obtain ⟨hf,_,hd,hg,hs⟩ := smooth h hz hb
  have tf : Tendsto Prod.fst (𝓝 ((z,0):E)) (𝓝 z) := continuousAt_fst
  by_cases hc : z ∈ circle1
  · have a : 0 < slope d B (z,0) := by rw [slope0 h.1 hz]; exact h.2 _ hc
    have b : glue d B (z,0) < 0 := by
      simpa [glue,normSq_eq_norm_sq,show ‖z‖ = 1 from hc] using a
    filter_upwards [hg.continuousAt.eventually (gt_mem_nhds b),
      hd.continuousAt.eventually (lt_mem_nhds (regular h hz).1),
      hs.continuousAt.eventually (lt_mem_nhds a),tf.eventually (outside h hc)] with p g j s f
    change (radiusSq (tubeMap d B p) ≤ 1 ↔ _) ∧ (radiusSq (tubeMap d B p) = 1 ↔ _)
    rw [same p g.le j s]
    exact ⟨⟨f,fun w => h.1.inside w⟩,⟨fun w => (h.1.proper _ (f w.le)).mp w,
      fun w => (h.1.proper _ (le_of_eq w)).mpr w⟩⟩
  · have a : radiusSq (tubeMap d B (z,0)) < 1 := by
      rw [(origin d B z).2]
      exact lt_of_le_of_ne (h.1.inside hz) (fun he => hc ((h.1.proper _ hz).mp he))
    have b : ‖z‖ < 1 := lt_of_le_of_ne hz hc
    filter_upwards [(rsmooth.continuous.continuousAt.comp hf.continuousAt).eventually
      (gt_mem_nhds a),tf.norm.eventually (gt_mem_nhds b)] with p hp hq
    exact ⟨iff_of_true hp.le hq.le,iff_of_false hp.ne hq.ne⟩

private def Good (f : E → E) (x : E) : Prop :=
  (f x ∈ ball4 ↔ x.1 ∈ disk2) ∧ (f x ∈ sphere3 ↔ x.1 ∈ circle1) ∧
    ContDiffAt ℝ 1 f x ∧ Function.Injective (fderiv ℝ f x)

private lemma local_chart {f : E → E} {x : E} (h : Good f x) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ f = e := by
  let A := (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ f x).toLinearMap h.2.2.2 rfl).toContinuousLinearEquiv
  have hh : HasStrictFDerivAt f (A : E →L[ℝ] E) x := h.2.2.1.hasStrictFDerivAt_fderiv one_ne_zero
  exact ⟨_,hh.mem_toOpenPartialHomeomorph_source,hh.toOpenPartialHomeomorph_coe.symm⟩

private lemma patch {f : E → E} (hf : ∀ z ∈ disk2, f (z,0) = d z)
    (hi : InjOn d disk2) (h : ∀ z ∈ disk2, ∀ᶠ p in 𝓝 ((z,0):E), Good f p) :
    ∃ e r, Tube d e r := by
  let K := disk2 ×ˢ ({0} : Set ℂ)
  have c : IsCompact K := compact.prod isCompact_singleton
  have z0 : InjOn f K := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩ ⟨b,y⟩ ⟨hb,hy⟩
    change x = 0 at hx
    change y = 0 at hy
    subst x y
    rw [hf _ ha,hf _ hb]
    exact fun he => Prod.ext (hi ha hb he) rfl
  have good : K ⊆ interior {p | Good f p} := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    change x = 0 at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h a ha)
  have loc : IsLocalHomeomorphOn f (interior {p | Good f p}) :=
    fun _ hp => local_chart (interior_subset (s := {p | Good f p}) hp)
  obtain ⟨W,ho,hw,hf'⟩ := z0.exists_isOpen_superset c (fun _ hp => loc.continuousAt (good hp))
    (by
      intro p hp
      obtain ⟨e,he,ef⟩ := loc _ (good hp)
      exact ⟨_,e.open_source.mem_nhds he,ef.symm ▸ e.injOn⟩)
  let U := W ∩ interior {p | Good f p}
  have hu : IsOpen U := ho.inter isOpen_interior
  have u : K ⊆ U := subset_inter hw good
  have l : IsLocalHomeomorphOn f U := loc.mono inter_subset_right
  have op : IsOpenMap (U.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    intro a
    change 𝓝 (f a.val) ≤ map (f ∘ (Subtype.val : U → E)) (𝓝 a)
    rw [← Filter.map_map,hu.isOpenEmbedding_subtypeVal.map_nhds_eq,l.map_nhds_eq a.property]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((hf'.mono (show U ⊆ W from inter_subset_left)).toPartialEquiv f U) l.continuousOn op hu
  have ep : ∀ᶠ w in 𝓝 (0:ℂ), ∀ z ∈ disk2, (z,w) ∈ U := by
    apply compact.eventually_forall_of_forall_eventually
    intro a ha
    exact continuous_swap.continuousAt.preimage_mem_nhds (hu.mem_nhds (u ⟨ha,rfl⟩))
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ep
  have all (p : E) (hp : p ∈ e.source) : Good f p := interior_subset (s := {p | Good f p}) hp.2
  refine ⟨e,r,hr,fun p hp => hs hp.2 p.1 hp.1,hf,fun p hp => (all p hp).1,
    fun p hp => (all p hp).2.1,?_,fun p hp => (all p hp).2.2⟩
  intro p hp
  constructor
  · rintro ⟨a,ha,hp'⟩
    have eq : (a,(0:ℂ)) = p := e.injOn (u (show (a,(0:ℂ)) ∈ K from ⟨ha,rfl⟩)) hp ((hf a ha).trans hp')
    rw [← eq]
    exact ⟨ha,rfl⟩
  · rintro ⟨ha,hp'⟩
    refine ⟨p.1,ha,?_⟩
    exact (hf p.1 ha).symm.trans (congrArg f (Prod.ext rfl hp'.symm))

theorem tube : Tube_Stmt := by
  intro k d h B hb
  apply patch (f := tubeMap d B) (fun z _ => (origin d B z).2) h.1.injective
  intro z hz
  obtain ⟨hs,hi⟩ := hb z hz
  have cs := (smooth h hz hs).1
  have ci := inj h hz hs hi
  have cc : ContDiffAt ℝ 1 (tubeMap d B) (z,0) := cs.of_le (by simp)
  filter_upwards [signs h hz hs,cc.eventually (by simp),
    (cs.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds ci)] with p a b c
  exact ⟨a.1,a.2,b,c⟩

end
end Frontier.RudolphTube
