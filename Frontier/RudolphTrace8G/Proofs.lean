module

public import Frontier.RudolphTrace8G.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8G
open Complex Finset
open scoped Real ComplexConjugate


lemma prim {n : ℕ} (p : 0 < n) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n p.ne'

lemma period {n : ℕ} (p : 0 < n) (k : ℕ) : root n ^ (k%n) = root n ^ k := by
  simpa only [← (prim p).eq_orderOf] using pow_mod_orderOf (root n) k

theorem resolves : Resolves_Stmt := by
  intro n p k h
  by_cases e : k = 0
  · simp [e]
  have ne : root n ^ k ≠ 1 :=
    fun w => Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero e) h (((prim p).pow_eq_one_iff_dvd k).mp w)
  rw [geom_sum_eq ne,← pow_mul,mul_comm,pow_mul,(prim p).pow_eq_one]
  simp [e]

def arc (t : ℝ) := Complex.exp ((↑(π*t) : ℂ) * I)

lemma arc_ne (t) : arc t ≠ 0 := Complex.exp_ne_zero _

lemma arc_plus (x y) : arc (x+y) = arc x * arc y := by
  unfold arc
  rw [← Complex.exp_add,mul_add,ofReal_add,add_mul]

lemma arc_neg (x) : arc (-x) = (arc x)⁻¹ := by
  unfold arc
  rw [mul_neg,ofReal_neg,neg_mul,Complex.exp_neg]

lemma root_arc (n i : ℕ) : root n ^ i = arc (i / (n : ℝ)) * arc (i / (n : ℝ)) := by
  unfold root arc
  rw [← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma dif (x : ℝ) :
    arc x * arc x - 1 = 2 * I * (Real.sin (π*x) : ℂ) * arc x := by
  have h : arc x - (arc x)⁻¹ = 2 * I * (Real.sin (π*x) : ℂ) := by
    rw [← arc_neg]
    unfold arc
    rw [mul_neg,ofReal_neg,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,
      Complex.sin_neg,Complex.ofReal_sin]
    ring
  rw [← h,sub_mul,inv_mul_cancel₀ (arc_ne x)]

lemma plus (x : ℝ) :
    arc x * arc x + 1 = 2 * (Real.cos (π*x) : ℂ) * arc x := by
  have h : arc x + (arc x)⁻¹ = 2 * (Real.cos (π*x) : ℂ) := by
    rw [← arc_neg]
    unfold arc
    rw [mul_neg,ofReal_neg,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,
      Complex.sin_neg,Complex.ofReal_cos]
    ring
  rw [← h,add_mul,inv_mul_cancel₀ (arc_ne x)]

lemma positive {x : ℝ} (p : 0 < x) (l : x < 1) : 0 < Real.sin (π*x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos p)
    (by simpa using (mul_lt_mul_of_pos_left l Real.pi_pos))

lemma pair {n i : ℕ} (p : 0 < n) (hi : i < n) (ne : i ≠ 0) :
    (kernel n i : ℂ) * (root n ^ i - 1) = I * (root n ^ i + 1) := by
  have nn : (0:ℝ) < n := by exact_mod_cast p
  have pos : (0:ℝ) < i := by exact_mod_cast Nat.pos_of_ne_zero ne
  have h : (Real.sin (π * (i/(n:ℝ))) : ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (positive (div_pos pos nn) ((div_lt_one nn).mpr (by exact_mod_cast hi))).ne'
  rw [root_arc,dif,plus,kernel,Real.cot_eq_cos_div_sin,ofReal_div]
  rw [div_mul_eq_mul_div,div_eq_iff h]
  ring

lemma step {n : ℕ} (p : 0 < n) (k : ℕ) (h : k+1 < n) :
    eval n (root n ^ (k+1)) - eval n (root n ^ k) =
      -I * (((if k = 0 then (n : ℂ) else 0) - 2) / n) := by
  let w (t r : ℕ) := (root n ^ t) ^ r
  have point (r) (hr : r ∈ range n) :
      (kernel n r : ℂ) * (1 - w (k+1) r) - (kernel n r : ℂ) * (1 - w k r) =
      -I * (w k r + w (k+1) r - (if r = 0 then 2 else 0)) := by
    by_cases e : r = 0
    · subst r; simp [w]; ring
    rw [ite_eq_right e]
    unfold w
    rw [pow_succ,mul_pow]
    linear_combination -((root n ^ k) ^ r) * pair p (mem_range.mp hr) e
  unfold eval
  rw [← sub_div,← sum_sub_distrib,← mul_div_assoc]
  change (∑ r ∈ range n, ((kernel n r : ℂ) * (1 - w (k+1) r) -
    (kernel n r : ℂ) * (1 - w k r))) / n = _
  rw [sum_congr rfl point,← mul_sum,sum_sub_distrib,sum_add_distrib]
  unfold w
  rw [resolves _ p _ (by omega : k < n),resolves _ p _ h]
  simp [p]

lemma before {n : ℕ} (p : 0 < n) (k : ℕ) (h : k < n) :
    eval n (root n ^ k) = -I * (saw n k : ℂ) := by
  induction k with
  | zero => simp [eval,saw]
  | succ k ih =>
    rw [sub_eq_iff_eq_add.mp (step p k h),ih (by omega)]
    have pn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
    simp only [saw,slope,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show k < n by omega),
      Nat.succ_ne_zero,ite_false]
    by_cases e : k = 0
    · subst k
      simp only [ite_true]
      push_cast
      field_simp
      ring
    rw [ite_eq_right e,ite_eq_right e]
    push_cast
    field_simp
    ring

theorem transform : Transform_Stmt := by
  intro n p k
  rw [← period p k,before p _ (Nat.mod_lt _ p)]
  simp [saw,slope]

end Frontier.RudolphTrace8G
end
