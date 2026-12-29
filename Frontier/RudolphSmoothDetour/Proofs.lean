module

public import Frontier.RudolphSmoothDetour.Statements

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

namespace Frontier.RudolphSmoothDetour

private lemma analytic_of_series {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), _root_.HasSum (fun n => a n * z^n) (f z)) :
    AnalyticAt ℂ f 0 := by
  refine ⟨ofScalars ℂ a, hasFPowerSeriesAt_iff'.mpr ?_⟩
  filter_upwards [h] with z hz
  simpa only [sub_zero, coeff_ofScalars, smul_eq_mul, mul_comm] using hz

theorem analytic : Analytic_Stmt := by
  intro m a y r h
  constructor
  · apply analytic_of_series (a := a)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) h.radius] with z hz
    exact h.series z (by simpa using hz)
  · have h0 := h.series 0 (by simpa using h.radius)
    have hz (n : ℕ) : a n * (0 : ℂ)^n = 0 := by
      cases n with
      | zero => simp [h.order 0 (Nat.zero_le _)]
      | succ n => simp
    simp only [hz] at h0
    exact h0.unique hasSum_zero

private def pair (z : Stage) := (z.p,z.q)

private lemma matching {a b : ℕ → ℂ} (ts : List Stage) :
    ∀ (us xs ys : List Stage) (e last base : ℕ), Chain a xs e last base ts →
    Chain b ys e last base us → ts.map pair = us.map pair →
    ∀ ζ : ℂ, ζ^e = 1 → ζ ≠ 1 →
      ∃ k ∈ ts.map Stage.β, (∀ j < k, a j * ζ^j = a j ∧ b j * ζ^j = b j) ∧
        a k * ζ^k ≠ a k ∧ b k * ζ^k ≠ b k := by
  induction ts with
  | nil =>
    intro us xs ys e last base h _ _ ζ he hn
    change e = 1 at h
    simp [h,hn] at he
  | cons t ts ih =>
    intro us xs ys e last base ha hb h ζ he hn
    cases us with
    | nil => simp at h
    | cons u us =>
      simp only [List.map_cons, List.cons.injEq, pair, Prod.mk.injEq] at h
      have A : Step a xs e last base t := ha.1
      have B : Step b ys e last base u := hb.1
      have eqp := h.1.1
      have eqq := h.1.2
      have af : u.after = t.after := by
        apply Nat.mul_right_cancel (m := t.p) (by have := A.positive.1; omega)
        rw [A.slope, eqp, B.slope]
      have be : u.β = t.β := by
        have H := B.recurrence
        rw [af, ← eqq, A.recurrence] at H
        exact (Nat.add_left_cancel H).symm
      by_cases hz : ζ^t.after = 1
      · have recB := hb.2
        rw [af,be,← eqp,← eqq] at recB
        obtain ⟨k,hk,hr⟩ := ih us _ _ _ _ _ ha.2 recB h.2 ζ hz hn
        exact ⟨k, List.mem_cons_of_mem _ hk, hr⟩
      have hd : ζ^t.β ≠ 1 := by
        intro hd
        apply hz
        rw [A.next, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff,
          orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
        exact ⟨he,hd⟩
      refine ⟨t.β, by simp, ?_, ?_, ?_⟩
      · intro j hj
        constructor
        · by_cases c : a j = 0
          · simp [c]
          obtain ⟨l, hl⟩ := A.first j hj c
          rw [hl, pow_mul, he, one_pow, mul_one]
        · by_cases c : b j = 0
          · simp [c]
          obtain ⟨l, hl⟩ := B.first j (hj.trans_eq be.symm) c
          rw [hl, pow_mul, he, one_pow, mul_one]
      · exact fun bad => hd (mul_left_cancel₀ A.support (bad.trans (mul_one _).symm))
      · have bu := B.support
        rw [be] at bu
        exact fun bad => hd (mul_left_cancel₀ bu (bad.trans (mul_one _).symm))

theorem matching_orders : Match_Stmt := by
  intro m n a b ts us ht hu h
  have hp : ts.map pair = us.map pair := by
    unfold pair
    simpa only [code, List.reverse_reverse] using congrArg List.reverse h
  have eq : m = n := by
    rw [← ht.2.1, ← hu.2.1]
    have h' := congrArg (fun l : List (ℕ × ℕ) => (l.map Prod.fst).prod) hp
    simpa only [List.map_map, Function.comp_def, pair] using h'
  subst n
  exact ⟨rfl, matching ts us [] [] m m 1 ht.1 hu.1 hp⟩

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

private lemma gap_series {m : ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (h : Normalized m a f r) {ζ : ℂ} (hz : ζ^m = 1) :
    ∀ᶠ z in 𝓝 (0 : ℂ), _root_.HasSum (fun n => diff a ζ n * z^n) (gap f ζ z) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) h.radius] with z hzr
  have zlt : ‖z‖ < r := by simpa using hzr
  have wlt : ‖ζ*z‖ < r := by
    rw [norm_mul, norm_eq_one_of_pow_eq_one hz h.positive.ne', one_mul]
    exact zlt
  simpa only [gap, diff, sub_mul, mul_pow, mul_assoc] using
    (h.series _ wlt).sub (h.series _ zlt)

private lemma detour_choice (m : ℕ) (ts : List Stage) (a b : ℕ → ℂ) :
    ∃ c : ℂ, c.re = 1 ∧ ∀ ζ ∈ nthRootsFinset m (1 : ℂ), ∀ k ∈ ts.map Stage.β,
      diff a ζ k ≠ 0 → diff b ζ k ≠ 0 → (c * (diff a ζ k / diff b ζ k)).im ≠ 0 := by
  let bad : ℂ × ℕ → ℝ := fun p =>
    let x := diff a p.1 p.2 / diff b p.1 p.2
    (-x.im / x.re)
  obtain ⟨s,hs⟩ := (((nthRootsFinset m (1 : ℂ)).product
    (ts.map Stage.β).toFinset).image bad).exists_notMem
  refine ⟨⟨1,s⟩, rfl, ?_⟩
  intro ζ hz k hk ha hb
  let x := diff a ζ k / diff b ζ k
  have hx : x ≠ 0 := div_ne_zero ha hb
  rw [Complex.mul_im]
  change 1 * x.im + s * x.re ≠ 0
  intro h
  by_cases re : x.re = 0
  · exact hx (Complex.ext re (by rw [re] at h; simpa using h))
  apply hs
  refine Finset.mem_image.mpr ⟨(ζ,k), Finset.mem_product.mpr
    ⟨hz, List.mem_toFinset.mpr hk⟩, ?_⟩
  change -x.im / x.re = s
  exact (div_eq_iff re).mpr (by linarith)

private lemma mix_sep {A B : ℂ} (hb : B ≠ 0) (hx : (A/B).im ≠ 0) (t : ℝ) :
    (1-t) • A + t • B ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : ℂ => (x / B).im) h
  simp only [Complex.real_smul, add_div, mul_div_assoc, div_self hb, mul_one,
    Complex.add_im, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    zero_div, zero_im] at h1
  have ht : t = 1 := by
    have hh := (mul_eq_zero.mp h1).resolve_right hx
    exact (sub_eq_zero.mp hh).symm
  simp [ht,hb] at h

private lemma gap_mix (f g : ℂ → ℂ) (ζ u : ℂ) (t : ℝ) :
    gap (mix t f g) ζ u = (1-t) • gap f ζ u + t • gap g ζ u := by
  unfold gap mix
  rw [smul_sub, smul_sub, add_sub_add_comm]

private lemma finish_apart {m : ℕ} {a b : ℕ → ℂ} {y w : ℂ → ℂ} {r s : ℝ}
    (hy : Normalized m a y r) (hw : Normalized m b w s) (c ζ : ℂ) (hz : ζ^m = 1)
    (k : ℕ) (lead : ∀ j < k, a j * ζ^j = a j ∧ b j * ζ^j = b j)
    (hb : diff b ζ k ≠ 0) (hc : (c * (diff a ζ k / diff b ζ k)).im ≠ 0) :
    ∀ᶠ u in 𝓝 (0 : ℂ), u ≠ 0 → ∀ t : ℝ,
      mix t (fun v => c * y v) w (ζ*u) ≠ mix t (fun v => c * y v) w u := by
  obtain ⟨f,hf,fe,ff⟩ := factor (k := k) (gap_series hy hz)
    (fun j hj => sub_eq_zero.mpr (lead j hj).1)
  obtain ⟨g,hg,ge,gg⟩ := factor (k := k) (gap_series hw hz)
    (fun j hj => sub_eq_zero.mpr (lead j hj).2)
  have gn : g 0 ≠ 0 := ge ▸ hb
  have H : ContinuousAt (fun u => (c * (f u / g u)).im) 0 :=
    continuous_im.continuousAt.comp (continuousAt_const.mul (hf.div hg gn))
  filter_upwards [H.eventually_ne (by simpa only [fe,ge] using hc :
    (c * (f 0 / g 0)).im ≠ 0), hg.eventually_ne gn] with u hd hgu
  intro hu t bad
  have ug := gg u hu
  have uf := ff u hu
  have hn : gap w ζ u ≠ 0 := by
    intro h
    rw [h, zero_div] at ug
    exact hgu ug
  have rel : c * (f u / g u) = (c * gap y ζ u) / gap w ζ u := by
    rw [uf,ug,div_div_div_cancel_right₀ (pow_ne_zero _ hu), mul_div_assoc]
  apply mix_sep hn (A := c * gap y ζ u) (by rw [← rel]; exact hd) t
  have hbad : gap (mix t (fun v => c * y v) w) ζ u = 0 := sub_eq_zero.mpr bad
  rw [gap_mix] at hbad
  simpa only [gap,mul_sub] using hbad

theorem detour : Detour_Stmt := by
  intro m n a b y w r s ts us hy hw ha hb h
  obtain ⟨eq,hm⟩ := matching_orders m n a b ts us ha hb h
  subst n
  obtain ⟨c,hc,hd⟩ := detour_choice m ts a b
  refine ⟨rfl,c,hc,?_,?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hy.radius] with u hur
    intro hu ζ hz hn t bad
    have l : ‖u‖ < r := by simpa using hur
    have l' : ‖ζ*u‖ < r := by
      rw [norm_mul, norm_eq_one_of_pow_eq_one hz hy.positive.ne', one_mul]
      exact l
    have cn : ((↑(1-t) : ℂ) + ↑t*c) ≠ 0 := by
      intro bad'
      have re := congrArg Complex.re bad'
      simp [hc] at re
    have eq : y (ζ*u) = y u := by
      apply mul_left_cancel₀ cn
      simpa only [mix,Complex.real_smul,add_mul,mul_assoc] using bad
    apply hn
    apply mul_right_cancel₀ hu
    rw [one_mul]
    exact hy.embedded _ _ l' l (by rw [mul_pow,hz,one_mul]) eq
  · have hsep : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ ζ ∈ nthRootsFinset m (1 : ℂ),
        ζ ≠ 1 → u ≠ 0 → ∀ t : ℝ,
          mix t (fun v => c * y v) w (ζ*u) ≠ mix t (fun v => c * y v) w u := by
      apply (eventually_all_finset _).mpr
      intro ζ hz
      by_cases hn : ζ = 1
      · exact Eventually.of_forall fun _ h' => False.elim (h' hn)
      have hz' := (mem_nthRootsFinset hy.positive _).mp hz
      obtain ⟨k,hk,lead,h1,h2⟩ := hm ζ hz' hn
      have hka : diff a ζ k ≠ 0 := sub_ne_zero.mpr h1
      have hkb : diff b ζ k ≠ 0 := sub_ne_zero.mpr h2
      filter_upwards [finish_apart hy hw c ζ hz' k lead hkb (hd ζ hz k hk hka hkb)]
        with u hu
      exact fun _ => hu
    filter_upwards [hsep] with u hu
    exact fun un ζ hz hn => hu ζ ((mem_nthRootsFinset hy.positive _).mpr hz) hn un

end Frontier.RudolphSmoothDetour
end
