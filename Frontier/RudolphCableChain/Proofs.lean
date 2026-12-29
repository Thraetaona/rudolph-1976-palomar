module

public import Frontier.RudolphCableChain.Statements

@[expose] public section



set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth
open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Polynomial

open Frontier.RudolphContact Frontier.RudolphDisplacement Frontier.RudolphSheetProduct
open Frontier.RudolphCableDegree Frontier.RudolphSmoothBraids
open Frontier.RudolphLongitude
open Frontier.RudolphCableTube Frontier.RudolphSmoothDetour Frontier.RudolphSmoothProfile
namespace Frontier.RudolphCableChain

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

private lemma apart {a : ℕ → ℂ} {t : Stage} {f g : ℂ → ℂ}
    (hf : Through a t f) (hg : Through a t g) {ζ : ℂ} {k : ℕ}
    (lt : k ≤ t.β) (lead : First a ζ k) :
    ∀ᶠ u in 𝓝[≠] (0:ℂ), ∀ s ∈ Icc (0:ℝ) 1, mix s f g (ζ*u) ≠ mix s f g u := by
  obtain ⟨F,c,e,x⟩ := leading hf lt lead
  obtain ⟨G,d,i,y⟩ := leading hg lt lead
  let v := diff a ζ k
  have p : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr lead.2)
  have E : ∀ᶠ u in 𝓝 (0:ℂ), F u ∈ Metric.ball v ‖v‖ := c.eventually
    (by rw [e]; exact Metric.ball_mem_nhds _ p)
  have D : ∀ᶠ u in 𝓝 (0:ℂ), G u ∈ Metric.ball v ‖v‖ := d.eventually
    (by rw [i]; exact Metric.ball_mem_nhds _ p)
  filter_upwards [(E.and D).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u h hu
  intro s hs bad
  have M := convex_ball v ‖v‖ h.1 h.2 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)
  have nul : (1-s) • F u + s • G u = 0 := by
    unfold mix at bad
    rw [x u hu,y u hu,← smul_div_assoc,← smul_div_assoc,← add_div,smul_sub,smul_sub,
      ← add_sub_add_comm,bad,sub_self,zero_div]
  rw [nul,Metric.mem_ball,dist_zero_left] at M
  exact lt_irrefl _ M

private lemma first {m : ℕ} {a : ℕ → ℂ} {t : Stage} (h : Contact m a t)
    (d : t.after = t.before.gcd t.β) {ζ : ℂ} (z : ζ ∈ roots m) (w : ζ^t.after ≠ 1) :
    ∃ k ≤ t.β, First a ζ k := by
  by_cases p : ζ ∈ roots t.before
  · have b := (mem_nthRootsFinset h.before _).mp p
    refine ⟨t.β,le_rfl,fun i hi => ?_,fun e => w ?_⟩
    · by_cases nz : a i = 0
      · simp [nz]
      obtain ⟨j,q⟩ := h.lower _ hi nz
      rw [q,pow_mul,b,one_pow,mul_one]
    rw [d,pow_gcd_eq_one]
    exact ⟨b,mul_left_cancel₀ h.nonzero (e.trans (mul_one _).symm)⟩
  obtain ⟨k,l,f⟩ := h.different _ z p
  exact ⟨k,l.le,f⟩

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

theorem tail : Tail_Stmt := by
  intro m a t mp az h d g A g0 hg
  have div : t.after ∣ t.β := by rw [d]; exact Nat.gcd_dvd_right _ _
  have n := (native _ _ _ mp h div).1
  have C : Through a t (fun u => cable a t (u^t.after)) := by
    simp_rw [n]
    exact (truncate a t).1
  have c0 : cable a t 0 = 0 := by
    simpa only [zero_pow h.after.ne'] using (n 0).trans (cut_zero az _)
  let f := fun u : ℂ => cable a t (u^t.after)
  let G := fun u : ℂ => g (u^t.after)
  have S : ∀ᶠ u in 𝓝[≠] (0:ℂ), ∀ ζ ∈ roots m, ζ^t.after ≠ 1 →
      ∀ s ∈ Icc (0:ℝ) 1, mix s f G (ζ*u) ≠ mix s f G u := by
    apply (Finset.eventually_all _).mpr
    intro ζ hz
    by_cases l : ζ^t.after = 1
    · exact Eventually.of_forall fun _ ne => (ne l).elim
    obtain ⟨_,p,q⟩ := first h d hz l
    exact (apart C hg p q).mono fun _ e _ => e
  have P : t.after * (m/t.before * t.p) = m := by
    rw [mul_comm (m/t.before),← mul_assoc,h.length,Nat.mul_div_cancel' h.divides]
  have e : m/t.before * t.p = m/t.after := by
    simpa [Nat.mul_div_cancel_left _ h.after] using congrArg (· / t.after) P
  have D : t.after * (m/t.after) = m := e ▸ P
  have p : 0 < m/t.after := Nat.div_pos (Nat.le_of_dvd mp ⟨_,D.symm⟩) h.after
  filter_upwards [self_mem_nhdsWithin,punctured S,(to_zero h.after).eventually
    ((good (analytic_cable a t 0) c0).and (good A g0))] with r rp sep q
  unfold satellite
  rw [e]
  apply interpolate p q.1 q.2
  intro s hs x hx y hy eq same
  obtain ⟨v,hv,rfl⟩ := root_circle hx h.after
  obtain ⟨w,hw,rfl⟩ := root_circle hy h.after
  simp only [← pow_mul,D] at eq
  have nz : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_eq (show ‖w‖ = 1 from hw).symm)
  have l : v/w ∈ roots m := (mem_nthRootsFinset mp _).mpr
    (by rw [div_pow,eq,div_self (pow_ne_zero _ nz)])
  by_contra ne
  have b : (v/w)^t.after ≠ 1 := by
    rw [ne_eq,div_pow,div_eq_one_iff_eq (pow_ne_zero _ nz)]
    exact ne
  apply sep (r • w) (norm_rad (show 0 < r from rp) hw) _ l b s hs
  rw [mul_smul_comm,div_mul_cancel₀ _ nz]
  simp only [mix,pow_scale] at same
  exact same


private lemma trunc {m : ℕ} {a : ℕ → ℂ} {s t : Stage} (h : Contact m a s)
    (e : s.before = t.after) (p : t.β < s.β) :
    Through a t (fun u => center a s (u^t.after)) := by
  simp_rw [← e,pull h]
  let b := fun i => if i < s.β then a i else 0
  refine ⟨b,fun i hi => ite_eq_left (hi.trans_lt p),?_⟩
  filter_upwards with u
  have eq : cut a s.β u = ∑ i ∈ Finset.range s.β, b i * u^i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [b,Finset.mem_range.mp hi]
  rw [eq]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  simp [b,mt Finset.mem_range.mpr hi]

private lemma connected {m : ℕ} {a : ℕ → ℂ} {y : ℂ → ℂ} {r : ℝ} {k : Loop}
    (n : Normalized m a y r) (reach : ∀ᶠ ρ in 𝓝[>] (0:ℝ), Isotopic (braid m y ρ) k)
    (ts : List Stage) :
    ∀ (t : Stage) {xs : List Stage} {e l b : ℕ}, Chain a xs e l b (t::ts) →
      (∀ u ∈ t::ts, Contact m a u) →
      ∀ᶠ ρ in 𝓝[>] (0:ℝ), (∀ u ∈ t::ts, Cabling m a u ρ) → ∀ v,
        Isotopic v (RudolphLongitude.core m a t ρ) → Installed m a ρ k (t::ts) v := by
  have az := n.order _ (Nat.zero_le _)
  induction ts with
  | nil =>
    intro t xs e l b ch cs
    obtain ⟨st,done⟩ := ch
    have d : t.after = 1 := done
    have tr : Through a t (fun u => y (u^t.after)) := by
      simp_rw [d,pow_one]
      refine ⟨a,fun _ _ => rfl,?_⟩
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) n.radius] with u hu
      exact n.series u (by simpa using hu)
    obtain ⟨A,z⟩ := analytic _ _ _ _ n
    have E := tail _ _ _ n.positive az (cs t (by simp)) (by rw [st.input,st.next]) _ A z tr
    simp only [d,Nat.div_one,pow_one] at E
    filter_upwards [E,reach] with ρ h f
    exact fun c v i => ⟨c _ (by simp),i,.trans _ _ _ (.rel _ _ h) f⟩
  | cons s ts ih =>
    intro t xs e l b ch cs
    obtain ⟨st,more⟩ := ch
    have next : Step a (xs ++ [t]) t.after t.β (t.p * t.q) s := more.1
    have C := cs s (by simp)
    have z : center a s 0 = 0 := by
      simpa only [zero_pow C.before.ne'] using (pull C 0).trans (cut_zero az _)
    have E := tail _ _ _ n.positive az (cs t (by simp)) (by rw [st.input,st.next])
      _ (analytic_center a s 0) z (trunc C next.input next.increasing)
    have G := ih s more (fun u hu => cs u (List.mem_cons_of_mem _ hu))
    filter_upwards [E,G] with ρ h g
    intro c v i
    refine ⟨c t (by simp),i,g (fun u hu => c u (List.mem_cons_of_mem _ hu)) _ ?_⟩
    unfold RudolphLongitude.core
    rw [next.input]
    exact .rel _ _ h

private lemma start {m : ℕ} {a : ℕ → ℂ} {t : Stage} (mp : 0 < m) (az : a 0 = 0)
    (c : Contact m a t) (eq : t.before = m) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Isotopic standard (RudolphLongitude.core m a t ρ) := by
  have z : center a t 0 = 0 := by
    simpa only [zero_pow c.before.ne'] using (pull c 0).trans (cut_zero az _)
  filter_upwards [(to_zero mp).eventually (good (analytic_center a t 0) z)] with ρ h
  unfold RudolphLongitude.core braid
  rw [eq,Nat.div_self mp]
  have T := interpolate (m := 1) (by decide) (f := fun _ => 0)
    (fun _ _ => ⟨analyticAt_const,by simp⟩) h
    (fun _ _ _ _ _ _ a _ => by simpa only [pow_one] using a)
  apply Relation.EqvGen.rel
  have e : strand 1 (fun _ => 0) = standard := by
    funext z
    simp [strand,standard]
  rwa [e] at T

theorem chain : Chain_Stmt := by
  intro k R
  have n := R.normalized
  have I : ∀ᶠ ρ in 𝓝[>] (0:ℝ), Isotopic (braid R.m R.y ρ) k :=
    R.small.mono fun ρ h => .symm _ _ (R.isotopy ρ h).2.1
  have H := R.tower
  have N := R.nonempty
  generalize R.ts = ts at H N ⊢
  cases ts with
  | nil => exact (N rfl).elim
  | cons t ts =>
    have f := contact _ _ _ n.positive n.order H
    have p := connected n I ts t H.1 f
    have b := start n.positive (n.order _ (Nat.zero_le _)) (f t (by simp)) H.1.1.input
    filter_upwards [p,b,cabling _ _ _ n.positive n.order H] with ρ E Q C
    exact E C _ Q

theorem algebraic : Algebraic_Stmt := by
  intro k A h
  obtain ⟨R⟩ := representative k A h
  exact ⟨R,chain k R⟩

end Frontier.RudolphCableChain
end
