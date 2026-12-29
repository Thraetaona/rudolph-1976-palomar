module

public import Frontier.RudolphPatternChart.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

namespace Frontier.RudolphPatternChart

variable {p q : ℕ}

theorem solid_compact (r : ℝ) : IsCompact (solid r) := by
  have e : solid r = (univ : Set Circle) ×ˢ Metric.closedBall (0:ℂ) r := by
    ext x
    simp [solid,Metric.mem_closedBall]
  rw [e]
  exact isCompact_univ.prod (isCompact_closedBall _ _)

theorem cutoff_one {w : ℂ} (hw : ‖w‖ ≤ 2) : cutoff w = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith),max_eq_right (by norm_num)]

theorem cutoff_zero {w : ℂ} (hw : 3 ≤ ‖w‖) : cutoff w = 0 := by
  unfold cutoff
  rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]

theorem cont_value (p q : ℕ) : Continuous (value p q) := by
  unfold value cutoff
  fun_prop

theorem small {x : Point} (hp : 0 < p) (h : x ∈ disk p q) : ‖x.2‖ < 2 := by
  change ‖value p q x‖ ≤ 1/2 at h
  unfold value at h
  have H := (norm_sub_norm_le _ _).trans h
  rw [norm_pow,norm_mul,norm_real,Real.norm_of_nonneg (show 0 ≤ cutoff x.2 from le_max_left _ _),norm_pow,
    Circle.norm_coe,one_pow,mul_one] at H
  have le : cutoff x.2 ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  by_contra! bad
  linarith [le_self_pow₀ (show 1 ≤ ‖x.2‖ by linarith) hp.ne']

private theorem slit (x : Circle) (q : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 1/2) :
    1 + v / (x:ℂ)^q ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  have l := (abs_le.mp (abs_re_le_norm (v / (x:ℂ)^q))).1
  rw [norm_div,norm_pow,Circle.norm_coe,one_pow,div_one] at l
  rw [add_re,one_re]
  linarith

theorem normal_cont (p q : ℕ) : ContinuousOn (normal p q) (solid (1/2)) := by
  have k : Continuous (fun x : Point => 1 + x.2 / (x.1:ℂ)^(p*q)) :=
    continuous_const.add (continuous_snd.div₀ (by fun_prop)
      (fun x => pow_ne_zero _ (Circle.coe_ne_zero _)))
  exact (show Continuous (fun x : Point => x.1^p) by fun_prop).continuousOn.prodMk
    ((show Continuous (fun x : Point => (x.1:ℂ)^q) by fun_prop).continuousOn.mul
      (((k.continuousOn.clog (fun x h => slit x.1 (p*q) h)).div_const _).cexp))

theorem normal_value (hp : 0 < p) (q : ℕ) {x : Point} (hx : x ∈ solid (1/2)) :
    value p q (normal p q x) = x.2 ∧ ‖(normal p q x).2‖ < 2 := by
  have np : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have eq : (normal p q x).2 ^ p = (x.1:ℂ)^(p*q) + x.2 := by
    simp only [normal,mul_pow,← exp_nat_mul,mul_div_cancel₀ _ np,
      exp_log (slitPlane_ne_zero (slit x.1 (p*q) hx))]
    rw [← pow_mul,mul_comm q,mul_add,mul_one,mul_div_cancel₀ _ (pow_ne_zero _ (Circle.coe_ne_zero _))]
  have bound := norm_add_le ((x.1:ℂ)^(p*q)) x.2
  rw [← eq,norm_pow,norm_pow,Circle.norm_coe,one_pow] at bound
  have lt : ‖(normal p q x).2‖ < 2 := by
    change ‖x.2‖ ≤ 1/2 at hx
    by_contra! bad
    linarith [le_self_pow₀ (show 1 ≤ ‖(normal p q x).2‖ by linarith) hp.ne']
  refine ⟨?_,lt⟩
  rw [value,cutoff_one lt.le,ofReal_one,one_mul,eq]
  change _ - ((x.1^p : Circle):ℂ)^q = _
  rw [Circle.coe_pow,← pow_mul,add_sub_cancel_left]

private theorem combine {x y : Circle} (c : p.Coprime q) (eq : y^p = x^q) :
    ∃ z : Circle, z^p = x ∧ z^q = y := by
  obtain ⟨a,b,h⟩ := c.isCoprime
  refine ⟨x^a * y^b,?_,?_⟩
  · rw [mul_pow,← zpow_natCast,← zpow_natCast (y^b),← zpow_mul,← zpow_mul,
      zpow_mul' y,zpow_natCast y,eq,← zpow_natCast x q,← zpow_mul,mul_comm (q:ℤ),
      ← zpow_add,h,zpow_one]
  · rw [mul_pow,← zpow_natCast,← zpow_natCast (y^b),← zpow_mul,← zpow_mul,
      zpow_mul' x,zpow_natCast x,← eq,← zpow_natCast y p,← zpow_mul,mul_comm (p:ℤ),
      ← zpow_add,h,zpow_one]

theorem onto (hp : 0 < p) (c : p.Coprime q) {x : Point} (hx : x ∈ disk p q) :
    ∃ z : Circle, normal p q (z,value p q x) = x := by
  let v := value p q x
  let r := exp (log (1 + v / (x.1:ℂ)^q) / p)
  have np : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have eq : (x.2 / r)^p = (x.1:ℂ)^q := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ (show r ≠ 0 from exp_ne_zero _))]
    unfold r
    rw [← exp_nat_mul,mul_div_cancel₀ _ np,exp_log (slitPlane_ne_zero (slit x.1 q hx)),
      mul_add,mul_one,mul_div_cancel₀ _ (pow_ne_zero _ (Circle.coe_ne_zero _))]
    unfold value
    rw [cutoff_one (small hp hx).le,ofReal_one,one_mul,add_sub_cancel]
  have one : ‖x.2 / r‖ = 1 := by
    have k := congrArg norm eq
    rw [norm_pow,norm_pow,Circle.norm_coe,one_pow] at k
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp k
  let y : Circle := ⟨x.2 / r,by
    change x.2 / r ∈ Metric.sphere (0:ℂ) 1
    rwa [Metric.mem_sphere,dist_zero_right]⟩
  obtain ⟨z,hz,hy⟩ := combine (x := x.1) (y := y) c
    (Circle.ext (by rw [Circle.coe_pow,Circle.coe_pow]; exact eq))
  refine ⟨z,Prod.ext hz ?_⟩
  change (z:ℂ)^q * exp (log (1 + v / (z:ℂ)^(p*q)) / p) = x.2
  rw [pow_mul,← Circle.coe_pow z p,hz,← Circle.coe_pow z q,hy]
  exact div_mul_cancel₀ _ (exp_ne_zero _)

theorem injective (hp : 0 < p) (c : p.Coprime q) :
    InjOn (normal p q) (solid (1/2)) := by
  intro x hx y hy h
  have e := (normal_value hp q hx).1.symm.trans
    ((congrArg (value p q) h).trans (normal_value hp q hy).1)
  have a : x.1^p = y.1^p := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [normal,e,pow_mul,← Circle.coe_pow,a] at b
  have b' : x.1^q = y.1^q := Circle.ext (by
    rw [Circle.coe_pow,Circle.coe_pow]
    exact mul_right_cancel₀ (exp_ne_zero _) b)
  have k : (x.1/y.1)^(p.gcd q) = 1 :=
    pow_gcd_eq_one.mpr ⟨by rw [div_pow,a,div_self'],by rw [div_pow,b',div_self']⟩
  rw [c.gcd_eq_one,pow_one,div_eq_one] at k
  exact Prod.ext k e

theorem central (p q : ℕ) (z : Circle) : normal p q (z,0) = strand p q z := by
  simp [normal,strand]

theorem chart : Chart_Stmt := by
  intro p q hp c
  refine ⟨central _ _,fun _ h => normal_value hp q h,?_,?_⟩
  · let _ : CompactSpace ↥(solid (1/2)) := isCompact_iff_compactSpace.mp (solid_compact _)
    have bij : BijOn (normal p q) (solid (1/2)) (disk p q) := by
      refine ⟨?_,injective hp c,?_⟩
      · intro x hx
        change ‖value p q (normal p q x)‖ ≤ _
        rw [(normal_value hp q hx).1]
        exact hx
      · intro x hx
        obtain ⟨z,hz⟩ := onto hp c hx
        exact ⟨(z,value p q x),hx,hz⟩
    have hc : Continuous (bij.equiv _) := ((continuousOn_iff_continuous_domRestrict.mp
      (normal_cont p q)).subtype_mk _)
    exact ⟨hc.homeoOfEquivCompactToT2,fun _ => rfl⟩
  · intro x
    constructor
    · intro h
      obtain ⟨z,hz⟩ := onto hp c (x := x) (by simp [disk,h])
      rw [h,central] at hz
      exact ⟨z,hz⟩
    · rintro ⟨z,rfl⟩
      rw [← central]
      exact (normal_value hp q (x := (z,0)) (by simp [solid])).1

theorem turn_pow (v : ℝ) (n : ℕ) : cis v ^ n = cis (v * n) := by
  induction n with
  | zero => simp [cis_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,mul_add,mul_one,cis_add]

theorem turn_div (v : ℝ) {n : ℕ} (h : 0 < n) : cis (v/n) ^ n = cis v := by
  rw [turn_pow,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem spin_value (hp : 0 < p) (hq : 0 < q) (t : ℝ) (x : Point) :
    value p q (spin p q t x) = (cis t : ℂ) * value p q x := by
  have k : cutoff ((cis (t/p):ℂ) * x.2) = cutoff x.2 := by
    simp only [cutoff,norm_mul,Circle.norm_coe,one_mul]
  simp only [value,spin,k,Circle.coe_mul,mul_pow,← Circle.coe_pow,turn_div t hp,turn_div t hq]
  ring

theorem rotation : Rotation_Stmt := by
  intro p q hp hq t x
  refine ⟨spin_value hp hq _ _,?_⟩
  let b := t * (1/(p*q:ℝ))
  have ep : cis b ^ p = cis (t/q) := by rw [turn_pow]; congr 1; unfold b; field_simp
  have eq : cis b ^ q = cis (t/p) := by rw [turn_pow]; congr 1; unfold b; field_simp
  have epq : cis b ^ (p*q) = cis t := by rw [pow_mul,ep,turn_div t hq]
  change normal p q (roll (1/(p*q:ℝ)) t x) = _
  simp only [normal,roll,spin,← show b = t * (1/(p*q:ℝ)) from rfl,
    mul_pow,ep,Circle.coe_mul,← Circle.coe_pow,eq,epq,
    mul_div_mul_left _ _ (Circle.coe_ne_zero _),mul_assoc]

end Frontier.RudolphPatternChart
end
