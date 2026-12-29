module

public import Frontier.RudolphLongitude.Statements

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
namespace Frontier.RudolphLongitude

lemma pow_scale (r : ℝ) (z : ℂ) (n : ℕ) : r^n • z^n = (r • z)^n := by
  rw [Complex.real_smul,Complex.real_smul,mul_pow,ofReal_pow]

theorem realize : Realize_Stmt := by
  intro m a ts mp az ht t hv r z
  obtain ⟨h,d,_,_,_⟩ := tower _ _ _ mp az ht _ hv
  have b : t.after ∣ t.β := by rw [d]; exact Nat.gcd_dvd_right _ _
  have P : t.after * (m / t.before * t.p) = m := by
    rw [mul_comm (m/t.before),← mul_assoc,h.length,Nat.mul_div_cancel' h.divides]
  have C : core m a t r (z^t.before) = braid m (cut a t.β) r z := by
    unfold core braid strand
    simp only [pow_scale,pull h,← pow_mul,Nat.mul_div_cancel' h.divides]
  have S : satellite m a t r (z^t.after) = braid m (cut a (t.β+1)) r z := by
    unfold satellite braid strand
    simp only [pow_scale,(native m a t mp h b).1,← pow_mul,P]
  refine ⟨C,S,?_⟩
  rw [← pow_mul,h.length,C,S]
  exact (truncate _ _).2 _

private def unitize (x : ℂ) := (max (1/2:ℝ) ‖x‖)⁻¹ • x

private lemma unitize_bound (x : ℂ) : ‖unitize x‖ ≤ 1 := by
  have p : 0 < max (1/2:ℝ) ‖x‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [unitize,norm_smul_of_nonneg (inv_nonneg.mpr p.le),inv_mul_le_iff₀ p,mul_one]
  exact le_max_right _ _

private lemma large {w : ℂ} (h : ‖w‖ < 1/2) : 1/2 < Real.sqrt (1 - normSq w) := by
  rw [Real.lt_sqrt (by norm_num),normSq_eq_norm_sq]
  nlinarith [norm_nonneg w]

private lemma recover {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ < 1/2) :
    unitize (chart z w).1 = z ∧ chart z w ∈ sphere3 := by
  have h := large hw
  have p : 0 < Real.sqrt (1 - normSq w) := by linarith
  have eq : ‖(chart z w).1‖ = Real.sqrt (1 - normSq w) := by
    simp only [chart,norm_smul_of_nonneg p.le,hz,mul_one]
  constructor
  · rw [unitize,eq,max_eq_right h.le]
    exact inv_smul_smul₀ p.ne' z
  change normSq (chart z w).1 + normSq w = 1
  rw [normSq_eq_norm_sq,eq,Real.sq_sqrt (Real.sqrt_pos.mp p).le,sub_add_cancel]

private lemma restore {x : E} (hx : x ∈ sphere3) (hw : ‖x.2‖ < 1/2) :
    ‖unitize x.1‖ = 1 ∧ chart (unitize x.1) x.2 = x := by
  change normSq x.1 + normSq x.2 = 1 at hx
  have eq : Real.sqrt (1 - normSq x.2) = ‖x.1‖ := by
    rw [← eq_sub_of_add_eq hx,normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have h : 1/2 < ‖x.1‖ := eq ▸ large hw
  have p : 0 < ‖x.1‖ := by linarith
  unfold unitize chart
  rw [max_eq_right h.le,eq,smul_inv_smul₀ p.ne',norm_smul_of_nonneg (inv_nonneg.mpr p.le),
    inv_mul_cancel₀ p.ne']
  exact ⟨rfl,rfl⟩

private def extend (F : C(E,ℂ)) (s : ℝ) (n : ℕ) : C(E,ℂ) :=
  ⟨fun x => F ((s:ℂ)^n * unitize x.1,x.2),by
    have c : Continuous unitize := by
      unfold unitize
      have n (x : ℂ) : max (1/2:ℝ) ‖x‖ ≠ 0 :=
        ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      fun_prop (disch := exact n _)
    fun_prop⟩

lemma root_circle {z : ℂ} (hz : z ∈ circle1) {e : ℕ} (p : 0 < e) :
    ∃ u ∈ circle1, u^e = z := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z p
  refine ⟨u,?_,hu⟩
  apply (pow_left_inj₀ (norm_nonneg u) zero_le_one p.ne').mp
  rw [one_pow,← norm_pow,hu]
  exact hz

lemma to_zero {n : ℕ} (p : 0 < n) :
    Tendsto (fun r : ℝ => r^n) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have q : Tendsto (fun r : ℝ => r^n) (𝓝[>] 0) (𝓝 ((0:ℝ)^n)) :=
      (show ContinuousAt (fun r : ℝ => r^n) 0 by fun_prop).continuousWithinAt
    rwa [zero_pow p.ne'] at q
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact pow_pos (show 0 < r from hr) n

lemma small_disk {f : ℂ → ℂ} (c : ContinuousAt f 0) (z : ‖f 0‖ < 1/2) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w : ℂ, ‖w‖ ≤ r → ‖f w‖ < 1/2 :=
  uniform (c.norm.eventually (gt_mem_nhds z))

private lemma unique {m : ℕ} {a : ℕ → ℂ} {t : Stage} (mp : 0 < m) (h : Contact m a t)
    {F : C(E,ℂ)} (f : ∀ v w, F (v^(m/t.before),w) = reduced m a t v w)
    {s : ℝ} (sp : 0 < s)
    (small : ∀ v : ℂ, ‖v‖ ≤ s → ‖center a t v‖ < 1/2)
    (x : E) (hx : x ∈ sphere3) :
    extend F s (m/t.before) x = 0 ↔
      x ∈ braid (m/t.before) (center a t) s '' circle1 := by
  let n := m/t.before
  have p : 0 < n := positive mp h
  constructor
  · intro e
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((s:ℂ)^n * unitize x.1) p
    change F ((s:ℂ)^n * unitize x.1,x.2) = 0 at e
    rw [← hv,f,reduced] at e
    obtain ⟨ξ,z,d⟩ := Finset.prod_eq_zero_iff.mp e
    have hz := (mem_nthRootsFinset p _).mp z
    have norm : ‖ξ * v‖ ^ n = s^n * ‖unitize x.1‖ := by
      rw [← norm_pow,mul_pow,hz,one_mul,hv,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg sp.le]
    have r : ‖ξ*v‖ ≤ s := le_of_pow_le_pow_left₀ p.ne' sp.le (by
      rw [norm]; exact mul_le_of_le_one_right (pow_nonneg sp.le n) (unitize_bound _))
    have w := sub_eq_zero.mp d
    obtain ⟨i,j⟩ := restore hx (by rw [w]; exact small _ r)
    let u := ξ*v/(s:ℂ)
    have sn : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr sp.ne'
    have t0 : u^n = unitize x.1 := by
      unfold u
      rw [div_pow,mul_pow,hz,one_mul,hv,mul_comm,
        mul_div_cancel_right₀ _ (pow_ne_zero _ sn)]
    refine ⟨u,?_,?_⟩
    · exact (pow_left_inj₀ (norm_nonneg u) zero_le_one p.ne').mp
        (by rw [one_pow,← norm_pow,t0,i])
    change chart (u^n) (center a t (s • u)) = x
    rw [t0,show s • u = ξ*v from by rw [Complex.real_smul]; exact mul_div_cancel₀ _ sn,← w,j]
  · rintro ⟨z,hz,rfl⟩
    have u : ‖z^n‖ = 1 := by rw [norm_pow,show ‖z‖ = 1 from hz,one_pow]
    have d := (recover u (small _ (norm_rad sp hz).le)).1
    change F ((s:ℂ)^n * unitize (chart (z^n) (center a t (s • z))).1,center a t (s • z)) = 0
    rw [d,← mul_pow,← Complex.real_smul,f,reduced]
    exact Finset.prod_eq_zero_iff.mpr ⟨1,(mem_nthRootsFinset p _).mpr (one_pow _),
      by rw [one_mul,sub_self]⟩

private lemma evaluate {m : ℕ} {a : ℕ → ℂ} {t : Stage} {F : C(E,ℂ)}
    (f : ∀ v w, F (v^(m/t.before),w) = reduced m a t v w)
    (s : ℝ) {z w : ℂ} (hz : z ∈ circle1) (hw : ‖w‖ < 1/2) :
    extend F s (m/t.before) (chart (z^(m/t.before)) w) = reduced m a t (s • z) w := by
  have u : ‖z^(m/t.before)‖ = 1 := by rw [norm_pow,show ‖z‖ = 1 from hz,one_pow]
  change F ((s:ℂ)^(m/t.before) * _,w) = _
  rw [(recover u hw).1,← mul_pow,← Complex.real_smul,f]

private lemma transfer {f g : ℂ → ℂ} {n : ℕ} (h : Winds f n) (e : ∀ z ∈ circle1, g z = f z) :
    Winds g n := by
  obtain ⟨u,c,b,a⟩ := h
  exact ⟨u,c,b,fun z hz => (e z hz).trans (a z hz)⟩

lemma cut_zero {a : ℕ → ℂ} (z : a 0 = 0) (n : ℕ) : cut a n 0 = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i = 0
  · simp [h,z]
  simp [zero_pow h]

private lemma longitude_stage {m : ℕ} {a : ℕ → ℂ} {t : Stage} (mp : 0 < m) (h : Contact m a t)
    (d : t.after ∣ t.β) (az : a 0 = 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ F : C(E,ℂ), Framing m a t r F := by
  obtain ⟨_,_,F,f⟩ := reduce _ _ _ mp h
  have c0 : center a t 0 = 0 := by
    simpa only [zero_pow h.before.ne'] using (pull h 0).trans (cut_zero az _)
  have w0 : cable a t 0 = 0 := by
    simpa only [zero_pow h.after.ne'] using ((native _ _ _ mp h d).1 0).trans (cut_zero az _)
  have c := small_disk (analytic_center a t 0).continuousAt (by rw [c0,norm_zero]; norm_num)
  have b := small_disk (analytic_cable a t 0).continuousAt (by rw [w0,norm_zero]; norm_num)
  filter_upwards [self_mem_nhdsWithin,(to_zero h.before).eventually c,
    (to_zero h.after).eventually b,(to_zero h.after).eventually (native _ _ _ mp h d).2.2,
    punctured (orders _ _ _ mp h).2] with r hr small sat link mer
  change 0 < r at hr
  let s := r^t.before
  let n := m/t.before
  have sp : 0 < s := pow_pos hr _
  refine ⟨extend F s n,unique mp h f sp small,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,eq⟩ := root_circle hz h.before
    have M := mer (r • u) (norm_rad hr hu)
    have e : (r • u)^t.before = s • z := by rw [← pow_scale,eq]
    have q : cut a t.β (r • u) = center a t (s • z) := by rw [← e,pull h]
    rw [e,q] at M
    have W := winding _ M.1 1 (by rw [M.2,Nat.cast_one])
    let w := center a t (s • z)
    have B := small_disk (f := fun v => w+v) (by fun_prop)
      (by simpa only [add_zero] using small _ (norm_rad sp hz).le)
    have u0 : ‖z^n‖ = 1 := by rw [norm_pow,show ‖z‖ = 1 from hz,one_pow]
    filter_upwards [W,B,self_mem_nhdsWithin] with δ wind slim δp
    change 0 < δ at δp
    refine ⟨fun y hy => (recover u0 (slim _ (norm_rad δp hy).le)).2,transfer wind ?_⟩
    intro y hy
    exact evaluate f s hz (slim _ (norm_rad δp hy).le)
  · apply transfer link
    intro z hz
    have u : z^t.p ∈ circle1 := by
      change ‖z^t.p‖ = 1
      rw [norm_pow,show ‖z‖ = 1 from hz,one_pow]
    have e := evaluate f s u (sat _ (norm_rad (pow_pos hr t.after) hz).le)
    have eq : s • z^t.p = (r^t.after • z)^t.p := by
      rw [← pow_scale,← pow_mul,h.length]
    rw [eq,← pow_mul,mul_comm t.p] at e
    exact e

theorem longitude : Longitude_Stmt := by
  intro m a ts mp az T
  let : DecidableEq Stage := Classical.decEq _
  simp only [← List.mem_toFinset]
  apply (Finset.eventually_all _).mpr
  intro t ht
  obtain ⟨h,d,_,_,_⟩ := tower _ _ _ mp az T _ (List.mem_toFinset.mp ht)
  exact longitude_stage mp h (by rw [d]; exact Nat.gcd_dvd_right _ _) (az _ (Nat.zero_le _))

end Frontier.RudolphLongitude
end
