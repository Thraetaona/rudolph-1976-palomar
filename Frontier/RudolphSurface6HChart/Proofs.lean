module

public import Frontier.RudolphSurface6HChart.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6HChart

open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge
open Set Complex
variable {p q : ℕ}

theorem power : Power_Stmt := by
  intro p hp q z w hw
  have eq : (ray p q z w).2 ^ p = (z:ℂ)^(p*q) + w := by
    change ((z:ℂ)^q * (1 + w / (z:ℂ)^(p*q))^((p:ℂ)⁻¹)) ^ p = _
    rw [mul_pow,cpow_nat_inv_pow _ hp.ne',← pow_mul,mul_comm q p,mul_add,mul_one,
      mul_div_cancel₀ _ (pow_ne_zero _ (Circle.coe_ne_zero _))]
  have bound := norm_add_le ((z:ℂ)^(p*q)) w
  rw [← eq,norm_pow,norm_pow,Circle.norm_coe,one_pow] at bound
  have lt : ‖(ray p q z w).2‖ ≤ 2 := by
    by_contra! bad
    linarith [le_self_pow₀ (show 1 ≤ ‖(ray p q z w).2‖ by linarith) hp.ne']
  refine ⟨eq,?_,lt⟩
  rw [value,cutoff_one lt,ofReal_one,one_mul,eq]
  change _ - ((z^p : Circle):ℂ)^q = _
  rw [Circle.coe_pow,← pow_mul,add_sub_cancel_left]

theorem rangeGrowth (r : Radial) (t : I) : 1/4 ≤ growth r t ∧ growth r t ≤ 1 := by
  unfold growth
  constructor <;> nlinarith [r.property.1,r.property.2,t.property.1,t.property.2]

theorem continuousRay (hp : 0 < p) (q : ℕ) {B : Type} [TopologicalSpace B]
    {z : B → Circle} {w : B → ℂ} (cz : Continuous z) (cw : Continuous w)
    (one : ∀ x, ‖w x‖ ≤ 1) : Continuous (fun a => ray p q (z a) (w a)) := by
  have re : 0 < ((p:ℂ)⁻¹).re := by
    rw [← ofReal_natCast,← ofReal_inv,ofReal_re]
    positivity
  let h (x : B) := 1 + w x / (z x:ℂ)^(p*q)
  have ch : Continuous h := continuous_const.add
    (cw.div₀ (by fun_prop) (fun x => pow_ne_zero _ (Circle.coe_ne_zero _)))
  have cp : Continuous (fun x => (h x)^((p:ℂ)⁻¹)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have k := (abs_le.mp (abs_re_le_norm (w x / (z x:ℂ)^(p*q)))).1
    rw [norm_div,norm_pow,Circle.norm_coe,one_pow,div_one] at k
    have rr : 0 ≤ (h x).re := by
      rw [show h x = _ from rfl,add_re,one_re]
      linarith [one x]
    exact (continuousAt_cpow_const_of_re_pos (.inl rr) re).comp ch.continuousAt
  exact (cz.pow _).prodMk ((show Continuous (fun x => (z x:ℂ)^q) by fun_prop).mul cp)

theorem chart : Chart_Stmt := by
  intro p hp q s v r
  have lon : Continuous (longitude s) := by
    cases s
    · exact continuous_inv
    · exact continuous_id
  have ng (t : I) : ‖(growth r t:ℂ)*v‖ = growth r t := by
    rw [norm_mul,Circle.norm_coe,mul_one,norm_real,Real.norm_of_nonneg
      (le_trans (by norm_num) (rangeGrowth r t).1)]
  refine ⟨continuousRay hp q (lon.comp continuous_fst)
    (show Continuous (fun a : Circle × I => (growth r a.2:ℂ) * v) by unfold growth; fun_prop)
    (fun a => by rw [ng]; exact (rangeGrowth r a.2).2),?_,?_⟩
  · intro z
    have ne : 1 + (r.val:ℂ)*v / (longitude s z:ℂ)^(p*q) ≠ 0 := by
      intro he
      have e := congrArg norm (eq_neg_of_add_eq_zero_left he)
      rw [norm_neg,norm_div,norm_pow,Circle.norm_coe,one_pow,div_one,RudolphBookAnnuli.norm,
        norm_one] at e
      linarith [r.property.2]
    simp [reach,growth,ray,location,normal]
    rw [cpow_def_of_ne_zero ne,div_eq_mul_inv (log _) (p:ℂ)]
  intro a
  obtain ⟨eq,hv,hn⟩ := power hp q (longitude s a.1) ((growth r a.2:ℂ)*v)
    (by rw [ng]; exact (rangeGrowth r _).2)
  have big : 0 < growth r a.2 := lt_of_lt_of_le (by norm_num) (rangeGrowth r _).1
  refine ⟨⟨hn.trans (by norm_num),?_⟩,?_⟩
  · change 1/4 ≤ ‖value p q (ray _ _ _ _)‖
    rw [hv,ng]
    exact (rangeGrowth r _).1
  unfold reach
  rw [hv]
  apply Circle.ext
  have nz := ofReal_ne_zero.mpr big.ne'
  rw [direction_val (mul_ne_zero nz (Circle.coe_ne_zero _)),ng,mul_div_cancel_left₀ _ nz]

end Frontier.RudolphSurface6HChart
end

