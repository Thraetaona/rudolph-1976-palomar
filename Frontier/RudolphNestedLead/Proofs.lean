module

public import Frontier.RudolphNestedLead.Statements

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
namespace Frontier.RudolphNestedLead

variable {f : ℂ → ℂ} {ζ c : ℂ} {k p : ℕ}

theorem shift_zero (ζ : ℂ) : Tendsto (fun u : ℂ => ζ*u) (𝓝 0) (𝓝 0) := by
  simpa only [mul_zero] using
    (show ContinuousAt (fun u : ℂ => ζ*u) 0 by fun_prop).tendsto

theorem near_one (p : ℕ) (a : AnalyticAt ℂ f 0) (h : f 0 = 0) :
    Tendsto (fun u => branch p (f u)) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
  have t := (branch_analytic a h p).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  simpa only [h,branch_zero] using t

theorem near_pow (hp : 0 < p) (a : AnalyticAt ℂ f 0) (h : f 0 = 0) :
    ∀ᶠ u in 𝓝 (0:ℂ), branch p (f u)^p = 1 + f u := by
  have d : ContinuousAt (fun u => 1 + f u) 0 := continuousAt_const.add a.continuousAt
  have e : 1 + f 0 ∈ slitPlane := by rw [h,add_zero]; exact one_mem_slitPlane
  filter_upwards [d.eventually (isOpen_slitPlane.mem_nhds e)] with u hu
  rw [RudolphBookNest.branch,← exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne'),
    exp_log (slitPlane_ne_zero hu)]

theorem branch_lead : Branch_Stmt := by
  intro p hp f a h ζ k c lead
  let x := fun u : ℂ => branch p (f (ζ*u))
  let y := fun u : ℂ => branch p (f u)
  let s := fun u => ∑ i ∈ Finset.range p, x u ^ i * y u ^ (p-1-i)
  have hy : Tendsto y (𝓝 (0:ℂ)) (𝓝 1) := by
    simpa only [y,h,branch_zero] using (branch_analytic a h p).continuousAt.tendsto
  have hx : Tendsto x (𝓝 (0:ℂ)) (𝓝 1) := hy.comp (shift_zero ζ)
  have hs : Tendsto s (𝓝 (0:ℂ)) (𝓝 p) := by
    have g := tendsto_finsetSum (Finset.range p) (fun i _ => (hx.pow i).mul (hy.pow (p-1-i)))
    simpa [s] using g
  have np : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  unfold Lead at lead ⊢
  apply (lead.div (hs.mono_left nhdsWithin_le_nhds) np).congr'
  have w := near_pow hp a h
  filter_upwards [((w.and ((shift_zero ζ).eventually w)).and (hs.eventually_ne np)).filter_mono
    nhdsWithin_le_nhds] with u hu
  have e : s u * (x u - y u) = f (ζ*u) - f u := by
    unfold s
    rw [geom_sum₂_mul]
    unfold x y
    rw [hu.1.2,hu.1.1,add_sub_add_left_eq_sub]
  change (f (ζ*u) - f u) / u^k / s u = (x u - y u) / u^k
  rw [← e,mul_div_assoc,mul_div_cancel_left₀ _ hu.2]

theorem raise_lead (L : Lead f ζ k c) (a : ℂ) {n : ℕ} (un : ζ^n = 1) :
    Lead (fun u => a * u^n * f u) ζ (n+k) (a*c) := by
  unfold Lead at *
  apply ((tendsto_const_nhds (x := a)).mul L).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have nz : u ≠ 0 := hu
  rw [mul_pow,un,one_mul,← mul_sub,pow_add,mul_assoc,← mul_div_assoc,
    mul_left_comm a (u^n),mul_div_mul_left _ _ (pow_ne_zero _ nz)]

theorem initial_lead (a : AnalyticAt ℂ f 0) (h : f 0 = 0) (p n : ℕ) (ζ d : ℂ) :
    Lead (fun u => d * u^n * branch p (f u)) ζ n (d * ζ^n - d) := by
  have x := near_one p a h
  have y : Tendsto (fun u => branch p (f (ζ*u))) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    have t := ((branch_analytic a h p).continuousAt.tendsto.comp (shift_zero ζ)).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    simpa only [Function.comp_def,h,branch_zero] using t
  have r := ((tendsto_const_nhds (x := d*ζ^n)).mul y).sub ((tendsto_const_nhds (x := d)).mul x)
  rw [mul_one,mul_one] at r
  apply r.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have nz : u ≠ 0 := hu
  rw [eq_div_iff (pow_ne_zero _ nz),mul_pow]
  ring

variable {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ}

theorem chain_lead (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0)
    (he : ζ^e = 1) (hj : ζ^j = 1) (hn : ζ ≠ 1) :
    ∃ k ∈ ts.map Stage.β, l < k ∧ First a ζ k ∧
      Lead (series a j d ts) ζ (k-j) ((a k * ζ^k - a k)/d) := by
  induction ts generalizing xs e l b j d with
  | nil =>
    have eq : e = 1 := ch
    rw [eq,pow_one] at he
    exact (hn he).elim
  | cons t ts ih =>
    obtain ⟨st,more⟩ := ch
    have nz : ζ ≠ 0 := by
      have ep : 0 < e := by have := st.lower; have := st.positive.1; rw [← st.slope]; positivity
      intro z
      exact zero_ne_one ((zero_pow ep.ne').symm.trans (z ▸ he : (0:ℂ)^e = 1))
    have tj : j < t.β := lt.trans_lt st.increasing
    have hp : 0 < t.p := by have := st.positive.1; omega
    by_cases ht : ζ^t.β = 1
    · have ha : ζ^t.after = 1 := by rw [st.next]; exact pow_gcd_eq_one.mpr ⟨he,ht⟩
      obtain ⟨k,hk,tk,f,Y⟩ := ih more le_rfl (gain_ne st) ha ht
      obtain ⟨an,z⟩ := series_analytic more le_rfl (gain a t)
      have r := branch_lead t.p hp _ an z ζ _ _ Y
      have u : ζ^(t.β-j) = 1 := by rw [pow_sub₀ _ nz tj.le,ht,hj,inv_one,one_mul]
      have v := raise_lead r (ratio a d t) u
      have ceq : ratio a d t * ((a k * ζ^k - a k) / gain a t / t.p) =
          (a k * ζ^k - a k)/d := by
        have ns := st.support
        have np : (t.p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        unfold ratio gain
        field_simp
      rw [ceq,show t.β-j+(k-t.β) = k-j from by omega] at v
      exact ⟨k,List.mem_cons_of_mem _ hk,st.increasing.trans tk,f,v⟩
    · have first : First a ζ t.β := by
        refine ⟨?_,fun bad => ht (mul_left_cancel₀ st.support (bad.trans (mul_one _).symm))⟩
        intro i hi
        by_cases hu : a i = 0
        · simp [hu]
        obtain ⟨m,eq⟩ := st.first i hi hu
        rw [eq,pow_mul,he,one_pow,mul_one]
      obtain ⟨an,z⟩ := series_analytic more le_rfl (gain a t)
      have v := initial_lead an z t.p (t.β-j) ζ (ratio a d t)
      have ceq : ratio a d t * ζ^(t.β-j) - ratio a d t =
          (a t.β * ζ^t.β - a t.β)/d := by
        rw [pow_sub₀ _ nz tj.le,hj,inv_one,mul_one]
        unfold ratio
        ring
      rw [ceq] at v
      exact ⟨t.β,by simp,st.increasing,first,v⟩

theorem lead : Lead_Stmt := by
  intro m a ts tower ζ he hn
  obtain ⟨k,hk,_,f,Y⟩ := chain_lead tower.1 (Nat.zero_le _) one_ne_zero he (pow_zero _) hn
  rw [Nat.sub_zero,div_one] at Y
  exact ⟨k,hk,f,Y⟩

end Frontier.RudolphNestedLead
end
