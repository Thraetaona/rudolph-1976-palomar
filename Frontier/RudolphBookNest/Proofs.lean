module

public import Frontier.RudolphBookNest.Statements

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
namespace Frontier.RudolphBookNest

variable {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ} {t : Stage}

theorem branch_zero (p : ℕ) : branch p 0 = 1 := by simp [branch]

theorem branch_analytic {y : ℂ → ℂ} (h : AnalyticAt ℂ y 0) (e : y 0 = 0) (p : ℕ) :
    AnalyticAt ℂ (fun u => branch p (y u)) 0 := by
  have c : AnalyticAt ℂ (fun u => 1 + y u) 0 := analyticAt_const.add h
  exact (c.clog (by rw [e,add_zero]; exact one_mem_slitPlane)).div_const.cexp

theorem series_analytic (ch : Chain a xs e l b ts) (lt : j ≤ l) (d : ℂ) :
    AnalyticAt ℂ (series a j d ts) 0 ∧ series a j d ts 0 = 0 := by
  induction ts generalizing xs e l b j d with
  | nil => exact ⟨analyticAt_const,rfl⟩
  | cons t ts ih =>
    obtain ⟨st,more⟩ := ch
    obtain ⟨h,z⟩ := ih more le_rfl (gain a t)
    have pos := lt.trans_lt st.increasing
    refine ⟨?_,?_⟩
    · exact (analyticAt_const.mul (analyticAt_id.fun_pow _)).mul (branch_analytic h z _)
    simp [series,zero_pow (Nat.sub_pos_of_lt pos).ne']

theorem analytic : Analytic_Stmt := by
  intro m a ts tower
  exact series_analytic tower.1 (Nat.zero_le _) _

theorem gain_ne (st : Step a xs e l b t) : gain a t ≠ 0 := by
  have hp : t.p ≠ 0 := by have := st.positive.1; omega
  exact div_ne_zero st.support (Nat.cast_ne_zero.mpr hp)

/-- τ is the residual longitude exponent. Its update is forced by q,
including contributions from all earlier contacts. -/
theorem core (ch : Chain a xs e l b ts) (lt : j ≤ l) {τ : ℕ}
    (rec : j + e * b = l + τ) (d : ℂ) (ρ : ℝ) (T : Chart) (z : Circle) :
    nest a ρ j d ts T (z,0) =
      T (z^e,(z:ℂ)^τ * series a j d ts (ρ • (z:ℂ))) := by
  induction ts generalizing xs e l b j τ d T with
  | nil =>
    have one : e = 1 := ch
    simp [nest,series,one]
  | cons t ts ih =>
    obtain ⟨st,more⟩ := ch
    have eq : t.after * t.q = τ + (t.β-j) := by
      have := st.recurrence
      have := st.increasing
      omega
    rw [nest,ih more le_rfl (τ := t.after*(t.p*t.q)) rfl]
    let v := series a t.β (gain a t) ts (ρ • (z:ℂ))
    have nz : (z:ℂ)^(t.after*(t.p*t.q)) ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero _)
    have norm : normal t.p t.q (z^t.after,(z:ℂ)^(t.after*(t.p*t.q))*v) =
        (z^e,(z:ℂ)^(t.after*t.q)*branch t.p v) := by
      simp only [normal,← pow_mul,st.slope,Circle.coe_pow,mul_div_cancel_left₀ _ nz,branch]
    unfold cable Function.comp
    rw [norm]
    simp only [resize,series,real_smul,mul_pow,eq,pow_add]
    unfold v
    simp only [real_smul]
    congr 2
    ring

theorem prep (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0)
    {r : ℝ} (hr : 1/4 ≤ r) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T, Ready T r → Ready (nest a ρ j d ts T) (1/4) := by
  induction ts generalizing xs e l b j d r with
  | nil =>
    exact Eventually.of_forall fun T' _ h => shrink h (by norm_num) hr
  | cons t ts ih =>
    obtain ⟨st,more⟩ := ch
    have rest := ih more le_rfl (gain_ne st) le_rfl
    have pos := Nat.sub_pos_of_lt (lt.trans_lt st.increasing)
    have rp : 0 < r := lt_of_lt_of_le (by norm_num) hr
    have tiny : ∀ᶠ (ρ : ℝ) in 𝓝 (0:ℝ), 4 * ‖ratio a d t * (ρ:ℂ)^(t.β-j)‖ < r := by
      have cont : Continuous (fun ρ : ℝ => 4 * ‖ratio a d t * (ρ:ℂ)^(t.β-j)‖) := by fun_prop
      have z : 4 * ‖ratio a d t * ((0:ℝ):ℂ)^(t.β-j)‖ < r := by
        rw [ofReal_zero,zero_pow pos.ne',mul_zero,norm_zero,mul_zero]
        exact rp
      exact (cont.continuousAt (x := (0:ℝ))).eventually (gt_mem_nhds z)
    filter_upwards [rest,tiny.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),self_mem_nhdsWithin]
      with ρ next hrho hρ
    intro T ready
    have nz : ratio a d t * (ρ:ℂ)^(t.β-j) ≠ 0 :=
      mul_ne_zero (div_ne_zero st.support nd)
        (pow_ne_zero _ (ofReal_ne_zero.mpr (show 0 < ρ from hρ).ne'))
    have hp : 0 < t.p := by have := st.positive.1; omega
    exact next _ (satellite _ (resized _ _ ready _ nz hrho.le) _ _ hp
      (hp.trans st.positive.2) st.primitive).1

theorem nested : Nest_Stmt := by
  intro m a ts tower
  refine ⟨?_,?_⟩
  · intro ρ z
    rw [model,core tower.1 (Nat.zero_le _) (τ := 0) (by simp),pow_zero,one_mul]
    rfl
  · exact (prep tower.1 (Nat.zero_le _) (one_ne_zero : (1:ℂ) ≠ 0) le_rfl).mono
      fun _ h => h _ (base.2 (1/4) (by norm_num) (by norm_num)).2.1

end Frontier.RudolphBookNest
end
