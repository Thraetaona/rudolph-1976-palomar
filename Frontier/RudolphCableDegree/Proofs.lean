module

public import Frontier.RudolphCableDegree.Statements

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
open Frontier.RudolphSmoothBraids
namespace Frontier.RudolphCableDegree

lemma uniform {P : ℂ → Prop} (e : ∀ᶠ z in 𝓝 (0:ℂ), P z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ r → P z := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp e
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  intro z hz
  exact h (by rw [dist_zero_right]; exact hz.trans_lt hr.2)

lemma punctured {P : ℂ → Prop} (e : ∀ᶠ z in 𝓝[≠] (0:ℂ), P z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z : ℂ, ‖z‖ = r → P z := by
  filter_upwards [uniform (eventually_nhdsWithin_iff.mp e),self_mem_nhdsWithin] with r h hr
  intro z hz
  apply h z hz.le
  intro t
  change z = 0 at t
  exact (show 0 < r from hr).ne' (by rw [← hz,t,norm_zero])

lemma norm_rad {r : ℝ} (p : 0 < r) {z : ℂ} (h : z ∈ circle1) : ‖r • z‖ = r := by
  rw [norm_smul_of_nonneg p.le,show ‖z‖ = 1 from h,mul_one]

theorem winding : Winding_Stmt := by
  intro f a n h
  obtain ⟨g,ag,nz,e⟩ := a.analyticOrderAt_eq_natCast.mp h
  filter_upwards [uniform ((ag.eventually_analyticAt.and (ag.continuousAt.eventually_ne nz)).and e),
    self_mem_nhdsWithin] with r H hr
  change 0 < r at hr
  have d (z : ℂ) (hz : z ∈ disk2) : ‖r • z‖ ≤ r := by
    rw [norm_smul_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hz
  refine ⟨fun z => (r:ℂ)^n * g (r • z),?_,?_,?_⟩
  · intro z hz
    exact (continuousAt_const.mul
      ((H _ (d z hz)).1.1.continuousAt.comp (by fun_prop))).continuousWithinAt
  · intro z hz
    exact mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')) (H _ (d z hz)).1.2
  · intro z hz
    dsimp only
    rw [(H _ (norm_rad hr hz).le).2,sub_zero,smul_eq_mul,Complex.real_smul,mul_pow]
    ring

lemma analytic_cable (a : ℕ → ℂ) (t : Stage) (v : ℂ) : AnalyticAt ℂ (cable a t) v :=
  ((analytic_center a t _).comp (analyticAt_id.pow _)).add
    (analyticAt_const.mul (analyticAt_id.pow _))

theorem native : Native_Stmt := by
  intro m a t mp h d
  have p := h.after
  have eq (u : ℂ) : cable a t (u^t.after) = cut a (t.β+1) u := by
    unfold cable
    rw [← pow_mul,h.length,pull h,← pow_mul,Nat.mul_div_cancel' d,(truncate a t).2]
  let F := fun v => reduced m a t (v^t.p) (cable a t v)
  have A (v : ℂ) : AnalyticAt ℂ F v :=
    Finset.analyticAt_fun_prod _ fun ξ _ => (analytic_cable a t v).sub
      ((analytic_center a t _).comp (analyticAt_const.mul (analyticAt_id.pow _)))
  have n : analyticOrderAt F 0 = ↑t.q := by
    let g := fun z : ℂ => z^t.after
    have G : AnalyticAt ℂ g 0 := analyticAt_id.pow _
    have z : g 0 = 0 := zero_pow p.ne'
    have e : F ∘ g = fun u => reduced m a t (u^t.before) (cut a (t.β+1) u) := by
      funext u
      simp only [Function.comp_apply,F,g,eq,← pow_mul,h.length]
    have f := (A _).analyticOrderAt_comp G
    have g0 : analyticOrderAt g 0 = t.after := by
      have s := analyticOrderAt_pow (analyticAt_id (𝕜 := ℂ) (z := (0:ℂ))) t.after
      rw [analyticOrderAt_id,nsmul_eq_mul,mul_one] at s
      exact s
    rw [e,((orders _ _ _ mp h).1 _ (truncate a t).1).2,z] at f
    simp only [sub_zero,g0] at f
    generalize analyticOrderAt F 0 = v at *
    cases v using ENat.recTopCoe with
    | top =>
      rw [ENat.top_mul (Nat.cast_ne_zero.mpr p.ne')] at f
      exact (ENat.natCast_ne_top _ f).elim
    | coe v =>
      rw [← Nat.cast_mul,mul_comm v] at f
      exact congrArg _ (Nat.eq_of_mul_eq_mul_left p (ENat.natCast_inj.mp f.symm))
  exact ⟨eq,n,winding F (A _) _ n⟩

private lemma steps {a : ℕ → ℂ} (ts : List Stage) :
    ∀ {xs : List Stage} {e l b : ℕ}, Chain a xs e l b ts → ∀ t ∈ ts,
      t.after = t.before.gcd t.β ∧ 0 < t.β ∧ 2 ≤ t.p ∧ t.p.Coprime t.q := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro xs e l b c v hv
    obtain ⟨s,tail⟩ := c
    rcases List.mem_cons.mp hv with rfl|h
    · exact ⟨by rw [s.input,s.next],lt_of_le_of_lt (Nat.zero_le _) s.increasing,
        s.positive.1,s.primitive⟩
    exact ih tail v h

theorem tower : Tower_Stmt := by
  intro m a ts mp z h t ht
  exact ⟨contact _ _ _ mp z h _ ht,steps ts h.1 t ht⟩

end Frontier.RudolphCableDegree
end
