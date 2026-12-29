module

public import Frontier.RudolphZZNeat.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZZNeat
open Frontier.RudolphSmooth Set Filter Complex
open scoped Topology ContDiff NNReal
noncomputable section

private lemma nsmooth : ContDiff ℝ ∞ normSq :=
  (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

private lemma disk_smooth {k d : Loop} (h : Disk k d) {z : ℂ} (hz : z ∈ disk2) :
    ContDiffAt ℝ ∞ d z := by
  obtain ⟨_, ho, hs, hd⟩ := h.smooth
  exact hd.contDiffAt (ho.mem_nhds (hs hz))

private lemma compact : IsCompact disk2 := by
  simpa [disk2, Metric.closedBall] using isCompact_closedBall (0 : ℂ) 1

private lemma start (d : Loop) : push d 0 = d := by
  funext z
  simp [push]

private lemma unchanged (d : Loop) (t : ℝ) : EqOn (push d t) d circle1 := by
  intro z hz
  change ‖z‖ = 1 at hz
  simp [push, normSq_eq_norm_sq, hz]

private def total (d : Loop) (p : ℝ × ℂ) : ℝ × E := (p.1,push d p.1 p.2)

private lemma smooth_total {k d : Loop} (h : Disk k d) {z : ℂ} (hz : z ∈ disk2) (t : ℝ) :
    ContDiffAt ℝ ∞ (total d) (t,z) := by
  have a : ContDiff ℝ ∞ (fun p : ℝ × ℂ => 1 + p.1 * (normSq p.2 - 1)) :=
    contDiff_const.add (contDiff_fst.mul ((nsmooth.comp contDiff_snd).sub contDiff_const))
  exact contDiffAt_fst.prodMk (a.contDiffAt.smul
    ((disk_smooth h hz).comp (t,z) contDiffAt_snd))

/-- The differential on a time slice is the restriction to vertical vectors. -/
private lemma slice (d : Loop) (t : ℝ) (z v : ℂ)
    (hf : DifferentiableAt ℝ (total d) (t,z)) :
    fderiv ℝ (total d) (t,z) (0,v) = (0,fderiv ℝ (push d t) z v) := by
  have ie := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk (hasFDerivAt_id z)
  have g := hf.hasFDerivAt.comp z ie
  have a : DifferentiableAt ℝ (push d t) z := g.snd.differentiableAt
  have g' := (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk a.hasFDerivAt
  exact DFunLike.congr_fun (g.unique g') v

private lemma total_inj {k d : Loop} (h : Disk k d) {z : ℂ} (hz : z ∈ disk2) :
    Function.Injective (fderiv ℝ (total d) (0,z)) := by
  have hf := (smooth_total h hz 0).differentiableAt (by simp)
  have fst := hf.hasFDerivAt.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0:ℝ),z)))
  intro x y e
  have ht : x.1 = y.1 := by
    have xt : (fderiv ℝ (total d) (0,z) x).1 = x.1 := DFunLike.congr_fun fst x
    have yt : (fderiv ℝ (total d) (0,z) y).1 = y.1 := DFunLike.congr_fun fst y
    rw [← xt, ← yt, e]
  have hsub : x - y = (0, x.2 - y.2) := Prod.ext (sub_eq_zero.mpr ht) rfl
  have ev : fderiv ℝ (total d) (0,z) (0,x.2-y.2) = 0 := by rw [← hsub,map_sub,e,sub_self]
  rw [slice d 0 z _ hf,start] at ev
  have he : fderiv ℝ d z (x.2 - y.2) = 0 := congrArg Prod.snd ev
  exact Prod.ext ht (sub_eq_zero.mp (h.immersion z hz (he.trans (map_zero _).symm)))

private lemma local_injection {f : ℝ × ℂ → ℝ × E} {x : ℝ × ℂ}
    (hs : ContDiffAt ℝ ∞ f x) (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ u ∈ 𝓝 x, InjOn f u := by
  let L := fderiv ℝ f x
  obtain ⟨K,hK,ha⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  have inv : 0 < K⁻¹ := inv_pos.mpr hK
  obtain ⟨u,hu,h⟩ := (hs.hasStrictFDerivAt_fderiv (by simp)).approximates_deriv_on_nhds
    (c := K⁻¹ / 2) (Or.inr (half_pos inv))
  have hinj := ((ha.domRestrict u).add_lipschitzWith h.lipschitz_sub
    (NNReal.half_lt_self inv.ne')).injective
  refine ⟨u, hu, ?_⟩
  intro a ha' b hb' eq
  have e : (⟨a,ha'⟩ : u) = ⟨b,hb'⟩ := by
    apply hinj
    change L a + (f a - L a) = L b + (f b - L b)
    rw [eq]
    abel
  exact congrArg Subtype.val e

private lemma immersion {k d : Loop} (h : Disk k d) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ disk2, Function.Injective (fderiv ℝ (push d t) z) := by
  have hi : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ disk2, Function.Injective
      (fderiv ℝ (total d) (t,z)) := by
    apply compact.eventually_forall_of_forall_eventually
    intro z hz
    exact ((smooth_total h hz 0).continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds (total_inj h hz))
  filter_upwards [hi] with t ht
  intro z hz x y e
  have hf := (smooth_total h hz t).differentiableAt (by simp)
  have h' : (0,x) = ((0 : ℝ),y) := by
    apply ht z hz
    rw [slice d t z x hf, slice d t z y hf, e]
  exact congrArg Prod.snd h'

/-- Work on the compact set of pairs. Near the diagonal use the local
injectivity of the total map, elsewhere the two values already differ. -/
private lemma injective {k d : Loop} (h : Disk k d) :
    ∀ᶠ t : ℝ in 𝓝 0, InjOn (push d t) disk2 := by
  let a (p : ℝ × ℂ × ℂ) := (p.1, p.2.1)
  let b (p : ℝ × ℂ × ℂ) := (p.1, p.2.2)
  have ca : Continuous a := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have cb : Continuous b := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ disk2 ×ˢ disk2,
      total d (t,p.1) = total d (t,p.2) → p.1 = p.2 := by
    apply (compact.prod compact).eventually_forall_of_forall_eventually
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    by_cases e : z = w
    · subst w
      obtain ⟨u,hu,hinj⟩ := local_injection (smooth_total h hz 0) (total_inj h hz)
      have l : ∀ᶠ p in 𝓝 ((0 : ℝ),z,z), a p ∈ u :=
        (ca.continuousAt (x := (0,z,z))).preimage_mem_nhds hu
      have r : ∀ᶠ p in 𝓝 ((0 : ℝ),z,z), b p ∈ u :=
        (cb.continuousAt (x := (0,z,z))).preimage_mem_nhds hu
      filter_upwards [l,r] with p hp hq
      intro eq
      exact congrArg Prod.snd (hinj hp hq eq)
    · have neq : total d (0,z) ≠ total d (0,w) := by
        intro bad
        have ew : push d 0 z = push d 0 w := congrArg Prod.snd bad
        rw [start] at ew
        exact e (h.injective hz hw ew)
      have line : ContinuousAt (fun p => total d (a p) - total d (b p)) ((0 : ℝ),z,w) :=
        ((smooth_total h hz 0).continuousAt.comp_of_eq (ca.continuousAt (x := (0,z,w))) rfl).sub
          ((smooth_total h hw 0).continuousAt.comp_of_eq (cb.continuousAt (x := (0,z,w))) rfl)
      filter_upwards [line.eventually_ne (sub_ne_zero.mpr neq)] with p hp
      intro eq
      exact (hp (sub_eq_zero.mpr eq)).elim
  filter_upwards [near] with t ht
  intro x hx y hy e
  exact ht (x,y) ⟨hx,hy⟩ (Prod.ext rfl e)

private lemma rad (a : ℝ) (x : E) : radiusSq (a • x) = a^2 * radiusSq x := by
  simp [radiusSq, normSq_eq_norm_sq, mul_pow, sq_abs, mul_add]

private lemma partial_disk {k d : Loop} (h : Disk k d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : InjOn (push d t) disk2)
    (hm : ∀ z ∈ disk2, Function.Injective (fderiv ℝ (push d t) z)) :
    Disk k (push d t) := by
  have shrinks (z : ℂ) (hz : z ∈ disk2) : radiusSq (push d t z) ≤ radiusSq (d z) := by
    have sq : normSq z ≤ 1 := by
      change ‖z‖ ≤ 1 at hz
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    have l : 0 ≤ 1 + t*(normSq z - 1) := by
      nlinarith [ht.2, mul_nonneg ht.1 (normSq_nonneg z)]
    have u : 1 + t*(normSq z - 1) ≤ 1 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr sq)]
    have a : 0 ≤ radiusSq (d z) := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
    rw [push, rad]
    exact mul_le_of_le_one_left a (by nlinarith)
  refine ⟨?_,hi,hm, ?_, ?_, ?_⟩
  · obtain ⟨s,ho,hs,hc⟩ := h.smooth
    have smooth : ContDiff ℝ ∞ (fun z : ℂ => 1 + t * (normSq z - 1)) :=
      contDiff_const.add (contDiff_const.mul (nsmooth.sub contDiff_const))
    exact ⟨s,ho,hs,smooth.contDiffOn.smul hc⟩
  · intro z hz
    exact (shrinks z hz).trans (h.inside hz)
  · intro z hz
    constructor
    · intro he
      exact (h.proper _ hz).mp (le_antisymm (h.inside hz)
        (le_trans (le_of_eq (Eq.symm he)) (shrinks z hz)))
    · intro hb
      rw [unchanged d t hb]
      exact (h.proper _ hz).mpr hb
  · exact (Set.EqOn.image_eq (unchanged d t)).trans h.rim

private lemma nslope (z : ℂ) : fderiv ℝ normSq z z = 2 * normSq z := by
  have r := Complex.reCLM.hasFDerivAt (x := z)
  have i := Complex.imCLM.hasFDerivAt (x := z)
  refine (DFunLike.congr_fun ((r.mul r).add (i.mul i)).fderiv z).trans ?_
  simp [normSq_apply, smul_eq_mul]
  ring

theorem gain : Gain_Stmt := by
  intro k d h z hz
  have hd : z ∈ disk2 := le_of_eq hz
  have e : radiusSq (d z) = 1 := (h.proper z hd).mpr hz
  have nc : normSq z = 1 := by rw [normSq_eq_norm_sq, show ‖z‖ = 1 from hz,one_pow]
  have hr : ContDiff ℝ ∞ radiusSq :=
    (nsmooth.comp contDiff_fst).add (nsmooth.comp contDiff_snd)
  have dr : DifferentiableAt ℝ (radiusSq ∘ d) z :=
    (hr.differentiable (by simp) _).comp z ((disk_smooth h hd).differentiableAt (by simp))
  constructor
  · have mx : IsMaxOn (radiusSq ∘ d) disk2 z := by
      apply isMaxOn_iff.mpr
      intro x hx
      exact (show radiusSq (d x) ≤ 1 from h.inside hx).trans_eq e.symm
    have cv : Convex ℝ disk2 := by
      simpa [disk2, Metric.closedBall] using convex_closedBall (0 : ℂ) 1
    have h0 : (0 : ℂ) ∈ disk2 := by simp [disk2]
    have le := mx.isLocalMaxOn.hasFDerivWithinAt_nonpos dr.hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (cv.segment_subset hd h0))
    rw [zero_sub,map_neg,neg_nonpos] at le
    exact le
  · intro t
    let g : ℂ → ℝ := fun x => 1 + t * (normSq x - 1)
    have eq : radiusSq ∘ push d t = g * g * (radiusSq ∘ d) := by
      funext x
      simp only [Function.comp_apply, push, rad, Pi.mul_apply, g, sq]
    have h1 := (((nsmooth.differentiable (by simp) z).hasFDerivAt.sub_const 1).const_mul t).const_add 1
    have h2 := (h1.mul h1).mul dr.hasFDerivAt
    rw [outward,eq]
    refine (DFunLike.congr_fun h2.fderiv z).trans ?_
    simp only [add_apply, smul_apply, Pi.mul_apply, smul_eq_mul,
      nc, sub_self, mul_zero, add_zero, nslope, Function.comp_apply, e, outward]
    ring

theorem family : Family_Stmt := by
  intro k d h
  have all := ((injective h).and (immersion h)).and (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1))
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp all
  refine ⟨r/2,half_pos hr,start d,?_⟩
  intro t ht
  have d0 : dist t 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hr)
  obtain ⟨⟨hi,hm⟩,lt⟩ := hr' d0
  have disk := partial_disk h t ⟨ht.1,lt.le⟩ hi hm
  refine ⟨disk, unchanged _ _, fun hp => ⟨disk, ?_⟩⟩
  intro z hz
  obtain ⟨a,b⟩ := gain _ _ h z hz
  rw [b]
  linarith

theorem neat : Neat_Stmt := by
  intro k d h
  obtain ⟨t,ht,_,all⟩ := family _ _ h
  obtain ⟨_,fix,ok⟩ := all t ⟨ht.le,le_rfl⟩
  exact ⟨_,ok ht,fun _ hz => fix hz⟩

end
end Frontier.RudolphZZNeat
