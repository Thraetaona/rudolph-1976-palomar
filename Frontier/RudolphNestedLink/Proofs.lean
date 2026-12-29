module

public import Frontier.RudolphNestedLink.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour
namespace Frontier.RudolphNestedLink

open Frontier.RudolphCableDegree
open FormalMultilinearSeries

-- Retain the earlier private series factorization and interpolation lemmas.
private lemma analytic_of_series {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), _root_.HasSum (fun n => a n * z^n) (f z)) :
    AnalyticAt ℂ f 0 := by
  refine ⟨ofScalars ℂ a, hasFPowerSeriesAt_iff'.mpr ?_⟩
  filter_upwards [h] with z hz
  simpa only [sub_zero, coeff_ofScalars, smul_eq_mul, mul_comm] using hz

private lemma factor {a : ℕ → ℂ} {f : ℂ → ℂ} {k : ℕ}
    (s : ∀ᶠ z in 𝓝 (0 : ℂ), _root_.HasSum (fun n => a n * z^n) (f z))
    (h : ∀ j < k, a j = 0) :
    ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ g 0 = a k ∧ ∀ z ≠ 0, g z = f z / z^k := by
  let g : ℂ → ℂ := fun z => if z = 0 then a k else f z / z^k
  refine ⟨g, ?_, by simp [g], fun z hz => by simp [g,hz]⟩
  apply AnalyticAt.continuousAt (𝕜 := ℂ)
  apply analytic_of_series (a := fun i => a (i+k))
  filter_upwards [s] with z hs
  by_cases hz : z = 0
  · subst z
    have eq : (fun i : ℕ => a (i+k) * (0 : ℂ)^i) =
        (fun i : ℕ => if i = 0 then a k else 0) := by
      funext i
      cases i <;> simp
    rw [eq, show g 0 = a k by simp [g]]
    exact hasSum_ite_eq 0 (a k)
  have hs' := (hasSum_nat_add_iff' k).mpr hs
  have h0 : ∑ i ∈ Finset.range k, a i * z^i = 0 := by
    exact Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range.mp hi), zero_mul]
  rw [h0, sub_zero] at hs'
  have hdiv := hs'.div_const (z^k)
  simp only [g, ite_eq_right hz]
  convert hdiv using 1
  funext i
  rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]

private def diff (a : ℕ → ℂ) (ζ : ℂ) (j : ℕ) := a j * ζ^j - a j
private def gap (f : ℂ → ℂ) (ζ u : ℂ) := f (ζ*u) - f u


private lemma interpolate {m : ℕ} (hm : 0 < m) {f g : ℂ → ℂ}
    (hf : ∀ z ∈ circle1, AnalyticAt ℝ f z ∧ ‖f z‖ < 1)
    (hg : ∀ z ∈ circle1, AnalyticAt ℝ g z ∧ ‖g z‖ < 1)
    (sep : ∀ t ∈ Icc (0 : ℝ) 1, Sheets m (mix t f g)) :
    Track (RudolphSmoothBraids.strand m f) (RudolphSmoothBraids.strand m g) := by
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


private lemma leading {a : ℕ → ℂ} {t : Stage} {y : ℂ → ℂ}
    (h : Through a t y) {ζ : ℂ} {k : ℕ} (lt : k ≤ t.β) (lead : First a ζ k) :
    ∃ f : ℂ → ℂ, ContinuousAt f 0 ∧ f 0 = diff a ζ k ∧
      ∀ z ≠ 0, f z = (y (ζ*z) - y z) / z^k := by
  obtain ⟨b,eq,s⟩ := h
  have c : Tendsto (fun z : ℂ => ζ*z) (𝓝 0) (𝓝 0) := by
    have p : Tendsto (fun z : ℂ => ζ*z) (𝓝 0) (𝓝 (ζ*0)) :=
      (show ContinuousAt (fun z : ℂ => ζ*z) 0 by fun_prop)
    rwa [mul_zero] at p
  have E : ∀ᶠ z in 𝓝 (0:ℂ), _root_.HasSum (fun i => diff b ζ i * z^i) (gap y ζ z) := by
    filter_upwards [s,c.eventually s] with z e g
    simpa only [diff,gap,sub_mul,mul_pow,mul_assoc] using g.sub e
  rw [show diff a ζ k = diff b ζ k by simp [diff,eq _ lt]]
  exact factor E fun i hi => by simp [diff,eq _ (hi.le.trans lt),lead.1 i hi]


private lemma good {f : ℂ → ℂ} (A : AnalyticAt ℂ f 0) (z : f 0 = 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w ∈ circle1,
      AnalyticAt ℝ (fun v => f (r • v)) w ∧ ‖f (r • w)‖ < 1 := by
  filter_upwards [self_mem_nhdsWithin,uniform A.eventually_analyticAt,
    small_disk A.continuousAt (by simp [z])] with r hr a b
  intro w hw
  have u := (norm_rad (show 0 < r from hr) hw).le
  refine ⟨?_,(b _ u).trans (by norm_num)⟩
  exact ((a _ u).restrictScalars (𝕜 := ℝ)).comp
    ((analyticAt_const (v := r) (𝕜 := ℝ) (x := w)).smul analyticAt_id)



private lemma both {m : ℕ} {a : ℕ → ℂ} {y : ℂ → ℂ} {r : ℝ} {ts : List Stage}
    (N : Normalized m a y r) (H : Tower m a ts) {ζ : ℂ} (hz : ζ^m = 1) (ne : ζ ≠ 1) :
    ∃ k c, c ≠ 0 ∧ Lead y ζ k c ∧ Lead (series a 0 1 ts) ζ k c := by
  obtain ⟨k,hk,F,v⟩ := lead _ _ _ H ζ hz ne
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hk
  have tr : Through a t y := by
    refine ⟨a,fun _ _ => rfl,?_⟩
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) N.radius] with u hu
    exact N.series u (by simpa using hu)
  obtain ⟨f,cf,ef,hf⟩ := leading tr le_rfl F
  refine ⟨t.β,_,sub_ne_zero.mpr F.2,?_,v⟩
  have d := cf.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  rw [ef] at d
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact hf u hu

private lemma collision {y w : ℂ → ℂ} {ζ c : ℂ} {k : ℕ} (nz : c ≠ 0)
    (h : Lead y ζ k c) (d : Lead w ζ k c) :
    ∀ᶠ u in 𝓝[≠] (0:ℂ), ∀ s ∈ Icc (0:ℝ) 1, mix s y w (ζ*u) ≠ mix s y w u := by
  have hc := Metric.ball_mem_nhds c (norm_pos_iff.mpr nz)
  unfold Lead at h d
  filter_upwards [h.eventually hc,d.eventually hc] with u l r
  intro t ht bad
  have M := convex_ball c ‖c‖ l r (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have nul : (1-t) • ((y (ζ*u) - y u) / u^k) + t • ((w (ζ*u) - w u) / u^k) = 0 := by
    unfold mix at bad
    rw [← smul_div_assoc,← smul_div_assoc,← add_div,smul_sub,smul_sub,
      ← add_sub_add_comm,bad,sub_self,zero_div]
  rw [nul,Metric.mem_ball,dist_zero_left] at M
  exact lt_irrefl _ M

theorem track : Track_Stmt := by
  intro m a y r ts N H
  let w := series a 0 1 ts
  have sep : ∀ᶠ u in 𝓝[≠] (0:ℂ), ∀ ζ ∈ roots m, ζ ≠ 1 →
      ∀ s ∈ Icc (0:ℝ) 1, mix s y w (ζ*u) ≠ mix s y w u := by
    apply (Finset.eventually_all _).mpr
    intro ζ hz
    by_cases n : ζ = 1
    · exact Eventually.of_forall fun _ ne => (ne n).elim
    obtain ⟨_,_,nz,l,d⟩ := both N H ((Polynomial.mem_nthRootsFinset N.positive _).mp hz) n
    exact (collision nz l d).mono fun _ e _ => e
  obtain ⟨Y,Y0⟩ := RudolphSmoothDetour.analytic _ _ _ _ N
  obtain ⟨W,W0⟩ := RudolphBookNest.analytic _ _ _ H
  filter_upwards [self_mem_nhdsWithin,punctured sep,good Y Y0,good W W0]
    with ρ rp s h g
  have sep' : ∀ t ∈ Icc (0:ℝ) 1, Sheets m
      (mix t (fun z => y (ρ • z)) (fun z => w (ρ • z))) := by
    intro t ht x hx z _ eq same
    have nx : x ≠ 0 := norm_pos_iff.mp (by rw [show ‖x‖ = 1 from hx]; norm_num)
    have q : z/x ∈ roots m := (Polynomial.mem_nthRootsFinset N.positive _).mpr (by
      rw [div_pow,← eq,div_self (pow_ne_zero _ nx)])
    by_contra bad
    have ne : z/x ≠ 1 := fun e => bad ((div_eq_one_iff_eq nx).mp e).symm
    apply s (ρ • x) (norm_rad rp hx) _ q ne t ht
    rw [mul_smul_comm,div_mul_cancel₀ _ nx]
    exact same.symm
  refine ⟨interpolate N.positive h g sep',strand_knot _ N.positive _ g ?_⟩
  have r1 := sep' 1 (by simp)
  rw [show mix 1 (fun z => y (ρ • z)) (fun z => w (ρ • z)) =
      (fun z => w (ρ • z)) from by funext z; simp [mix]] at r1
  exact r1

theorem link : Link_Stmt := by
  intro k R
  obtain ⟨center,all⟩ := nested _ _ _ R.tower
  filter_upwards [chain k R,track _ _ _ _ _ R.normalized R.tower,all,R.small] with ρ h t b u
  have I : Isotopic k (binding R.m R.a R.ts ρ) :=
    .trans _ _ _ (R.isotopy _ u).2.1 (.rel _ _ t.1)
  exact ⟨h,t.2,I,inverse_laws.2.1 _ t.2,inverse_laws.2.2.2 _ _ I,center ρ,b⟩

end Frontier.RudolphNestedLink
end
