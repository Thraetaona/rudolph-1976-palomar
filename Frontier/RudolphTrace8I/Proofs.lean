module

public import Frontier.RudolphTrace8I.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8I
open Complex Finset Module
open scoped Real ComplexConjugate
open Frontier.RudolphTrace8G Frontier.RudolphTrace8H
variable {E : Type} [AddCommGroup E] [Module ℝ E] {A : E ≃ₗ[ℝ] E}
  {b : LinearMap.BilinForm ℝ E} {n : ℕ}


def line (b : LinearMap.BilinForm ℝ E) (A : E ≃ₗ[ℝ] E) (n k : ℕ) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (entry b A n k)
    (by intros; simp [entry,map_add,mul_add,Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [entry,map_smul,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,
        Complex.real_smul,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring)
    (by intros; simp [entry,map_add,mul_add,Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [entry,map_smul,smul_eq_mul,Complex.ofReal_mul,Complex.real_smul,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring)

theorem resolution : Resolution_Stmt := by
  intro E _ _ b A n p x y
  have core (r : ℕ) (hr : r ∈ range n) :
      (∑ k ∈ range n, conj ((root n ^ k)^r) * ↑(b ((A^r) x) y)) =
        if r = 0 then (n : ℂ) * ↑(b x y) else 0 := by
    have ex (k : ℕ) : (root n ^ k)^r = (root n ^ r)^k := by rw [← pow_mul,mul_comm k r,pow_mul]
    simp only [ex]
    rw [← sum_mul,← map_sum,resolves n p r (mem_range.mp hr)]
    by_cases e : r = 0
    · simp [e]
    simp [e]
  rw [← Complex.re_sum]
  unfold entry
  rw [sum_comm,sum_congr rfl core]
  simp [p]

lemma unit (p : 0 < n) (k r : ℕ) :
    (root n ^ k)^r * conj ((root n ^ k)^r) = 1 := by
  rw [← pow_mul,phase p _,map_mul,conjArc]
  have ne := arc_ne (slope n (k*r))
  field_simp

lemma left (d : Cyclic b A n) (k : ℕ) (x y : E) :
    entry b A n k (A x) y = root n ^ k * entry b A n k x y := by
  let f := fun r : ℕ => conj ((root n ^ k)^r) * ↑(b ((A^r) x) y)
  have per : f n = f 0 := by
    unfold f
    rw [← pow_mul,mul_comm k n,pow_mul,(prim d.pos).pow_eq_one,d.period]
    simp
  have shift := Finset.sum_range_sub f n
  rw [Finset.sum_sub_distrib,per,sub_self] at shift
  have q : conj (root n ^ k) * entry b A n k (A x) y = entry b A n k x y := by
    change _ = ∑ r ∈ range n, f r
    rw [← sub_eq_zero.mp shift]
    unfold entry
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    unfold f
    rw [pow_succ',map_mul,mul_assoc,pow_succ]
    rfl
  have e := unit d.pos k 1
  rw [pow_one] at e
  rw [← q,← mul_assoc,e,one_mul]

lemma right (d : Cyclic b A n) (k : ℕ) (x y : E) :
    entry b A n k x (A y) = conj (root n ^ k) * entry b A n k x y := by
  have h : entry b A n k (A x) (A y) = entry b A n k x y := by
    unfold entry
    apply sum_congr rfl
    intro r _
    rw [show (A^r) (A x) = A ((A^r) x) from
      congrArg (fun f : E ≃ₗ[ℝ] E => f x) ((pow_succ A r).symm.trans (pow_succ' A r)),d.iso]
  rw [left d] at h
  have e := unit d.pos k 1
  rw [pow_one,mul_comm] at e
  rw [← h,← mul_assoc,e,one_mul]

theorem intertwine : Intertwine_Stmt := by
  intro E _ _ b A n d k r x y
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' A]
    change entry b A n k (A ((A^r) x)) y = _ ∧ entry b A n k x (A ((A^r) y)) = _
    rw [left d,right d,ih.1,ih.2,pow_succ' (root n ^ k),map_mul,mul_assoc,mul_assoc]
    exact ⟨rfl,rfl⟩

theorem positive : Positive_Stmt := by
  intro E _ _ b A n d k x
  let c (r : ℕ) := conj ((root n ^ k)^r)
  let v (f : ℕ → ℝ) := ∑ r ∈ range n, f r • (A^r) x
  let y := v (fun r => (c r).re)
  let z := v (fun r => (c r).im)
  let m := line b A n k
  have recover (f : ℕ → ℝ) :
      m x (v f) = ∑ r ∈ range n, (f r : ℂ) * c r * m x x := by
    unfold v
    rw [map_sum]
    apply sum_congr rfl
    intro r _
    rw [map_smul,Complex.real_smul,mul_assoc]
    exact congrArg (fun t : ℂ => ↑(f r) * t) ((intertwine d k r x x).2)
  have norm : m x y - I * m x z = (n : ℂ) * m x x := by
    unfold y z
    rw [recover,recover,mul_sum,← sum_sub_distrib]
    trans ∑ _r ∈ range n, m x x
    · apply sum_congr rfl
      intro r _
      have cr : ((c r).re : ℂ) - I * ↑(c r).im = conj (c r) := by
        apply Complex.ext <;> simp
      have e : conj (c r) * c r = 1 := by
        unfold c
        rw [starRingEnd_self_apply]
        exact unit d.pos k r
      linear_combination (c r * m x x) * cr + (m x x) * e
    rw [sum_const,card_range,nsmul_eq_mul]
  have re : b y y = (m x y).re := by
    change b (∑ r ∈ range n, (c r).re • (A^r) x) y = (entry b A n k x y).re
    rw [map_sum b,LinearMap.sum_apply,entry,Complex.re_sum]
    apply sum_congr rfl
    intro r _
    simp [c]
  have im : b z z = (m x z).im := by
    change b (∑ r ∈ range n, (c r).im • (A^r) x) z = (entry b A n k x z).im
    rw [map_sum b,LinearMap.sum_apply,entry,Complex.im_sum]
    apply sum_congr rfl
    intro r _
    simp [c]
  apply nonneg_of_mul_nonneg_right (a := (n:ℝ)) _ (by exact_mod_cast d.pos)
  change 0 ≤ (n:ℝ) * (m x x).re
  have t := congrArg Complex.re norm
  simp [← re,← im] at t
  linarith [d.metric y,d.metric z]

end Frontier.RudolphTrace8I
end
