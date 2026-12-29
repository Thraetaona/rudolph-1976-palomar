module

public import Frontier.RudolphSmoothBraids.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology FormalMultilinearSeries Polynomial
open scoped ContDiff Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets

open Frontier.RudolphSmoothDetour
namespace Frontier.RudolphSmoothBraids

private lemma pos {v : ℂ} (h : ‖v‖ < 1) : 0 < 1 - normSq v := by
  rw [normSq_eq_norm_sq]
  have e := pow_lt_pow_left₀ h (norm_nonneg _) (show 2 ≠ 0 by decide)
  simpa using sub_pos.mpr e

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma smooth_scale {f : V → ℂ} {x : V}
    (h : AnalyticAt ℝ f x) (l : ‖f x‖ < 1) :
    ContDiffAt ℝ ∞ (fun v => Real.sqrt (1 - normSq (f v))) x := by
  have a : ContDiffAt ℝ ∞ (fun v => (f v).re) x :=
    reCLM.contDiff.contDiffAt.comp x h.contDiffAt
  have b : ContDiffAt ℝ ∞ (fun v => (f v).im) x :=
    imCLM.contDiff.contDiffAt.comp x h.contDiffAt
  have ns : ContDiffAt ℝ ∞ (fun v => normSq (f v)) x := (a.mul a).add (b.mul b)
  exact (contDiffAt_const.sub ns).sqrt (pos l).ne'

private lemma smooth {s : Set V} (m : ℕ) (f g : V → ℂ)
    (hf : ∀ x ∈ s, AnalyticAt ℝ f x ∧ ‖f x‖ < 1) (hg : ContDiff ℝ ∞ g) :
    SmoothNear s (fun x => (Real.sqrt (1 - normSq (f x)) • (g x)^m,f x)) := by
  let U := {x | AnalyticAt ℝ f x ∧ ‖f x‖ < 1}
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact hx.1.eventually_analyticAt.and
      (hx.1.continuousAt.norm.eventually_lt continuousAt_const hx.2)
  refine ⟨U, hu, fun x hx => hf x hx, hu.contDiffOn_iff.mpr ?_⟩
  intro x hx
  exact ((smooth_scale hx.1 hx.2).smul (hg.contDiffAt.pow m)).prodMk hx.1.contDiffAt

private lemma regular {m : ℕ} (hm : 0 < m) {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ circle1)
    (h : AnalyticAt ℝ f z) (l : ‖f z‖ < 1) : tangent (strand m f) z ≠ 0 := by
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq (show ‖z‖ = 1 from hz).symm)
  let A : ℂ → ℝ := fun v => Real.sqrt (1 - normSq (f v))
  have ha : 0 < A z := Real.sqrt_pos.mpr (pos l)
  let d := fderiv ℝ A z (I*z)
  have da : HasFDerivAt A (fderiv ℝ A z) z :=
    ((smooth_scale h l).differentiableAt (by simp)).hasFDerivAt
  have H := (da.smul ((hasFDerivAt_id (𝕜 := ℝ) z).pow m)).prodMk
    ((h.contDiffAt (n := ∞)).differentiableAt (by simp)).hasFDerivAt
  have e : (tangent (strand m f) z).1 =
      ((↑(A z) * m * I + ↑d) : ℂ) * z^m := by
    unfold tangent
    rw [show fderiv ℝ (strand m f) z = _ from H.fderiv]
    simp only [ContinuousLinearMap.prod_apply, _root_.add_apply,
      ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
      nsmul_eq_mul, ContinuousLinearMap.id_apply, smul_eq_mul, id_eq,
      Complex.real_smul, d]
    have hpow : z^(m-1) * z = z^m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [← hpow]
    ring
  intro bad
  rw [bad,Prod.fst_zero] at e
  have ee := (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hn)
  have hi := congrArg Complex.im ee
  simp only [add_im, mul_im, mul_re, ofReal_im, ofReal_re, natCast_im,
    natCast_re, I_re, I_im, zero_im, zero_mul, mul_zero, mul_one, add_zero, sub_zero] at hi
  exact mul_ne_zero ha.ne' (Nat.cast_ne_zero.mpr hm.ne') hi

theorem strand_knot : Strand_Stmt := by
  intro m hm f hf sep
  refine ⟨smooth m f id hf contDiff_id, ?_, ?_, ?_⟩
  · intro z hz
    have hp := pos (hf z hz).2
    change normSq (Real.sqrt (1 - normSq (f z)) • z^m) + normSq (f z) = 1
    rw [normSq_eq_norm_sq, norm_smul, norm_pow, show ‖z‖ = 1 from hz, one_pow,
      mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp.le, sub_add_cancel]
  · intro z hz w hw e
    have ef : f z = f w := congrArg Prod.snd e
    apply sep z hz w hw _ ef
    have e1 := congrArg Prod.fst e
    simp only [strand, ← ef] at e1
    exact smul_right_injective ℂ (Real.sqrt_pos.mpr (pos (hf z hz).2)).ne' e1
  · intro z hz
    exact regular hm hz (hf z hz).1 (hf z hz).2

theorem sweep : Sweep_Stmt := by
  intro m hm F hf sep
  refine ⟨fun x => strand m (fun z => F (x.1,z)) x.2,
    smooth m F Prod.snd (fun x hx => hf _ hx.1 _ hx.2) contDiff_snd, ?_,
    fun _ _ => rfl, fun _ _ => rfl⟩
  intro t ht
  apply strand_knot m hm _ _ (sep t ht)
  intro z hz
  exact ⟨(hf t ht z hz).1.comp₂ analyticAt_const analyticAt_id, (hf t ht z hz).2⟩

private lemma norm_rad {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ circle1) : ‖ρ • z‖ = ρ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, show ‖z‖ = 1 from hz, mul_one]

private lemma good_sheets {m : ℕ} {a : ℕ → ℂ} {y : ℂ → ℂ} {r ρ : ℝ}
    (h : Normalized m a y r) (hg : Good y r ρ) : Sheets m (fun z => y (ρ • z)) := by
  intro z hz w hw e eq
  apply smul_right_injective ℂ hg.1.ne'
  exact h.embedded _ _ ((norm_rad hg.1 hz).trans_lt hg.2.1)
    ((norm_rad hg.1 hw).trans_lt hg.2.1)
    (by dsimp; rw [mul_pow, mul_pow, e]) eq

private lemma good_limit {y : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : AnalyticAt ℂ y 0) (e : y 0 = 0) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Good y r ρ := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (h.eventually_analyticAt.and
    (h.continuousAt.norm.eventually_lt continuousAt_const
      (by simp [e] : ‖y 0‖ < 1)))
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with ρ hρ hρr hρd
  refine ⟨hρ,hρr,fun u hu => hd ?_⟩
  rw [dist_zero_right]
  exact hu.trans_lt hρd

private lemma radial {y : ℂ → ℂ} {r ρ : ℝ} (h : Good y r ρ)
    {z : ℂ} (hz : z ∈ circle1) :
    AnalyticAt ℝ (fun v => y (ρ • v)) z ∧ ‖y (ρ • z)‖ < 1 := by
  have hu := h.2.2 _ (norm_rad h.1 hz).le
  have A : AnalyticAt ℝ (fun v : ℂ => ρ • v) z :=
    (analyticAt_const (v := ρ) (𝕜 := ℝ) (x := z)).smul analyticAt_id
  exact ⟨(hu.1.restrictScalars (𝕜 := ℝ)).comp A, hu.2⟩

theorem radius : Radius_Stmt := by
  intro m a y r h
  obtain ⟨A,e⟩ := analytic m a y r h
  refine ⟨good_limit h.radius A e, ?_, ?_⟩
  · intro ρ hρ
    exact strand_knot m h.positive _ (fun _ hz => radial hρ hz) (good_sheets h hρ)
  intro ρ σ hρ hσ
  let v : ℝ → ℝ := fun t => (1-t) * ρ + t * σ
  have gv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Good y r (v t) := by
    have lo : min ρ σ ≤ v t := by
      dsimp [v]
      nlinarith [min_le_left ρ σ, min_le_right ρ σ, ht.1, ht.2]
    have hi : v t ≤ max ρ σ := by
      dsimp [v]
      nlinarith [le_max_left ρ σ, le_max_right ρ σ, ht.1, ht.2]
    refine ⟨lt_of_lt_of_le (lt_min hρ.1 hσ.1) lo,
      lt_of_le_of_lt hi (max_lt hρ.2.1 hσ.2.1), ?_⟩
    intro u hu
    rcases le_max_iff.mp (hu.trans hi) with le|le
    · exact hρ.2.2 u le
    · exact hσ.2.2 u le
  have H : Track (braid m y (v 0)) (braid m y (v 1)) := by
    apply sweep m h.positive (fun p => y (v p.1 • p.2)) _ (fun t ht => good_sheets h (gv t ht))
    intro t ht z hz
    have g := gv t ht
    have hu := g.2.2 _ (norm_rad g.1 hz).le
    have av : AnalyticAt ℝ (fun p : ℝ × ℂ => v p.1) (t,z) :=
      ((analyticAt_const.sub analyticAt_fst).mul analyticAt_const).add
        (analyticAt_fst.mul analyticAt_const)
    have ap : AnalyticAt ℝ (fun p : ℝ × ℂ => v p.1 • p.2) (t,z) := av.smul analyticAt_snd
    exact ⟨(hu.1.restrictScalars (𝕜 := ℝ)).comp_of_eq ap rfl,hu.2⟩
  simpa [v] using H

private lemma interpolate {m : ℕ} (hm : 0 < m) {f g : ℂ → ℂ}
    (hf : ∀ z ∈ circle1, AnalyticAt ℝ f z ∧ ‖f z‖ < 1)
    (hg : ∀ z ∈ circle1, AnalyticAt ℝ g z ∧ ‖g z‖ < 1)
    (sep : ∀ t ∈ Icc (0 : ℝ) 1, Sheets m (mix t f g)) :
    Track (strand m f) (strand m g) := by
  let F : ℝ × ℂ → ℂ := fun p => mix p.1 f g p.2
  have a : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ circle1, AnalyticAt ℝ F (t,z) ∧ ‖F (t,z)‖ < 1 := by
    intro t ht z hz
    have ft : AnalyticAt ℝ (fun p : ℝ × ℂ => f p.2) (t,z) :=
      (hf z hz).1.comp_of_eq analyticAt_snd rfl
    have gt : AnalyticAt ℝ (fun p : ℝ × ℂ => g p.2) (t,z) :=
      (hg z hz).1.comp_of_eq analyticAt_snd rfl
    constructor
    · exact (((analyticAt_const (v := (1 : ℝ))).sub analyticAt_fst).smul ft).add
        (analyticAt_fst.smul gt)
    · have c1 : f z ∈ Metric.ball (0 : ℂ) 1 := by simpa using (hf z hz).2
      have c2 : g z ∈ Metric.ball (0 : ℂ) 1 := by simpa using (hg z hz).2
      have c := convex_ball (0 : ℂ) 1 c1 c2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
      simpa only [Metric.mem_ball, dist_zero_right, F, mix] using c
  have h := sweep m hm F a sep
  simpa [F,mix] using h

private lemma apart_track {m : ℕ} (hm : 0 < m) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (f0 : f 0 = 0)
    (hg : AnalyticAt ℂ g 0) (g0 : g 0 = 0) (sep : Apart m f g) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Track (braid m f ρ) (braid m g ρ) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp sep
  filter_upwards [good_limit hδ hf f0, good_limit hδ hg g0] with ρ hρ hρ'
  apply interpolate hm (fun _ hz => radial hρ hz) (fun _ hz => radial hρ' hz)
  intro t _ z hz w _ hpow heq
  have hu : ρ • z ≠ 0 := norm_pos_iff.mp ((norm_rad hρ.1 hz).symm ▸ hρ.1)
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq (show ‖z‖ = 1 from hz).symm)
  by_contra ne
  have lt : dist (ρ • z) 0 < δ := by rw [dist_zero_right, norm_rad hρ.1 hz]; exact hρ.2.1
  have pw : (w/z)^m = 1 := by rw [div_pow,← hpow,div_self (pow_ne_zero _ hn)]
  have nz : w/z ≠ 1 := fun e => ne (div_eq_one_iff_eq hn |>.mp e).symm
  apply hd lt hu (w/z) pw nz t
  rw [mul_smul_comm,div_mul_cancel₀ _ hn]
  exact heq.symm

theorem equal : Equal_Stmt := by
  intro m n a b y w r s ts us hy hw ha hb h ρ σ hρ hσ
  obtain ⟨eq,c,_,h1,h2⟩ := detour m n a b y w r s ts us hy hw ha hb h
  subst n
  obtain ⟨ay,ey⟩ := analytic m a y r hy
  obtain ⟨aw,ew⟩ := analytic m b w s hw
  have ac : AnalyticAt ℂ (fun z => c * y z) 0 := analyticAt_const.mul ay
  have ec : (fun z => c * y z) 0 = 0 := by simp [ey]
  have t1 := apart_track hy.positive ay ey ac ec h1
  have t2 := apart_track hy.positive ac ec aw ew h2
  obtain ⟨τ,⟨ht1,ht2⟩,gy,gw⟩ := ((t1.and t2).and
    ((radius m a y r hy).1.and (radius m b w s hw).1)).exists
  exact .trans _ _ _ (.rel _ _ ((radius m a y r hy).2.2 ρ τ hρ gy))
    (.trans _ _ _ (.rel _ _ ht1) (.trans _ _ _ (.rel _ _ ht2)
      (.rel _ _ ((radius m b w s hw).2.2 τ σ gw hσ))))

theorem core : Core_Stmt := by
  intro a y r _ ρ hρ
  have h : Track (braid 1 y ρ) (strand 1 (fun _ => 0)) := by
    apply interpolate zero_lt_one (fun _ hz => radial hρ hz)
      (fun _ _ => ⟨analyticAt_const, by simp⟩)
    intro _ _ z _ w _ e _
    simpa using e
  have eq : strand 1 (fun _ => 0) = standard := by
    funext z
    simp [strand,standard]
  rwa [eq] at h

end Frontier.RudolphSmoothBraids
end
