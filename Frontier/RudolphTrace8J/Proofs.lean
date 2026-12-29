module

public import Frontier.RudolphTrace8J.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8J
open Complex Finset Module
open scoped Real ComplexConjugate
open Frontier.RudolphTrace8G Frontier.RudolphTrace8H
variable {E : Type} [AddCommGroup E] [Module ℝ E] {A : E ≃ₗ[ℝ] E}
  {b : LinearMap.BilinForm ℝ E} {n : ℕ}
open Frontier.RudolphTrace8I


lemma operate (f : E →ₗ[ℝ] ℂ) (z : ℂ)
    (h : ∀ r : ℕ, ∀ x, f ((A^r) x) = z^r * f x) (n : ℕ) (x) :
    f (fourierOp A n x) = eval n z * f x := by
  unfold fourierOp eval
  rw [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,Complex.real_smul,
    Complex.ofReal_inv,div_eq_inv_mul,mul_assoc,sum_mul]
  apply congrArg ((n:ℂ)⁻¹ * ·)
  apply sum_congr rfl
  intro r _
  rw [LinearMap.smul_apply,map_smul,Complex.real_smul,LinearMap.sub_apply,
    End.one_apply,map_sub,LinearEquiv.coe_coe,h]
  ring

lemma equiv (f : E →ₗ[ℝ] ℂ) (z : ℂ)
    (h : ∀ r : ℕ, ∀ x, f ((A^r) x) = z^r * f x) (n j : ℕ) (x) :
    f (jump A n j x) =
      (eval n z + eval n (z^j) - eval n (z^(j+1))) * f x := by
  have e (m : ℕ) (r : ℕ) (y) : f (((A^m)^r) y) = (z^m)^r * f y := by
    rw [← pow_mul,← pow_mul,h]
  unfold jump
  rw [LinearMap.sub_apply,LinearMap.add_apply,map_sub,map_add,
    operate f z h,operate f _ (e j),operate f _ (e (j+1))]
  ring

lemma multiplier (p : 0 < n) (j k : ℕ) :
    eval n (root n ^ k) + eval n ((root n ^ k)^j) - eval n ((root n ^ k)^(j+1)) =
      -I * ↑(bend n k j) := by
  rw [← pow_mul,← pow_mul,transform _ p,transform _ p,transform _ p,bend]
  push_cast
  ring

lemma evalConj (n : ℕ) (z : ℂ) : eval n (conj z) = conj (eval n z) := by
  simp [eval,map_sum]

theorem scalar : Scalar_Stmt := by
  intro E _ _ b A n h j k x y
  let z := root n ^ k
  let P := line b A n k
  have hl (v : E) (r : ℕ) (w : E) :
      P.flip v ((A^r) w) = z^r * P.flip v w := (intertwine h k r w v).1
  have hr (v : E) (r : ℕ) (w : E) :
      P v ((A^r) w) = (conj z)^r * P v w :=
    (intertwine h k r v w).2.trans (by rw [map_pow]; rfl)
  constructor
  · exact (equiv (P.flip y) z (hl y) n j x).trans
      (congrArg (fun a => a * P.flip y x) (multiplier h.pos j k))
  constructor
  · have m : eval n (conj z) + eval n ((conj z)^j) - eval n ((conj z)^(j+1)) =
        I * ↑(bend n k j) := by
      rw [← map_pow,← map_pow,evalConj,evalConj,evalConj,
        ← map_add,← map_sub,multiplier h.pos j k,map_mul,map_neg,Complex.conj_I,neg_neg,
        Complex.conj_ofReal]
    exact (equiv (P x) (conj z) (hr x) n j y).trans (congrArg (fun a => a * P x y) m)
  change P (x - (A^j) x) (∑ r ∈ range (j+1), (A^r) y) = _ * P x y
  have yh (v : E) : P v (∑ r ∈ range (j+1), (A^r) y) =
      conj (∑ r ∈ range (j+1), z^r) * P v y := by
    rw [map_sum,map_sum,sum_mul]
    exact sum_congr rfl fun r _ => (intertwine h k r v y).2
  have xh : P ((A^j) x) y = z^j * P x y := (intertwine h k j x y).1
  rw [yh,map_sub,LinearMap.sub_apply,xh,← diagonal n h.pos k j]
  unfold z
  ring

lemma segment_eval (h : Cyclic b A n) (j : ℕ) (x y : E) :
    (n:ℝ) * segment b A j x y = ∑ k ∈ range n,
      (-I * (amplitude n k j : ℂ) * entry b A n k x y).re := by
  change (n:ℝ) * b (x - (A^j) x) ((∑ r ∈ range (j+1), (A^r).toLinearMap) y) = _
  rw [LinearMap.sum_apply,← resolution b A h.pos]
  exact sum_congr rfl fun k _ => congrArg Complex.re (scalar h j k x y).2.2

lemma product (p : 0 < n) (k j : ℕ) :
    0 ≤ amplitude n k j * bend n k j ∧
    (amplitude n k j * bend n k j = 0 → bend n k j = 0) ∧
    amplitude n k j * (bend n k j)^2 = amplitude n k j := by
  rcases sense n p k j with ⟨e,d⟩|⟨e,d⟩|⟨e,d⟩
  · simp [d,e]
  · simp [e,d.ne',d.le]
  simp [e,d.ne,d.le]

theorem compression : Compression_Stmt := by
  intro E _ _ b A n h defn j J ω
  have np : (0:ℝ) < n := by exact_mod_cast h.pos
  have square (x y : E) : ω x (J (J y)) = -ω x y := by
    apply mul_left_cancel₀ np.ne'
    unfold ω J
    rw [mul_neg,segment_eval h,segment_eval h,← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    rw [(scalar h j k x _).2.1,(scalar h j k x _).2.1]
    rcases sense n h.pos k j with ⟨e,d⟩|⟨e,d⟩|⟨e,d⟩
    · simp [d]
    · simp [e]
    simp [e]
  refine ⟨square,?_⟩
  intro x
  let m (k : ℕ) := (entry b A n k x x).re
  have low (k) : 0 ≤ amplitude n k j * bend n k j * m k :=
    mul_nonneg (product h.pos _ _).1 (RudolphTrace8I.positive h k x)
  have iden : (n:ℝ) * ω x (J x) =
      ∑ k ∈ range n, amplitude n k j * bend n k j * m k := by
    unfold ω J
    rw [segment_eval h]
    apply sum_congr rfl
    intro k _
    rw [(scalar h j k x x).2.1]
    simp [m]
    ring
  by_cases high : 0 < ω x (J x)
  · exact Or.inr high
  left
  have null : J x = 0 := by
    apply defn
    apply (mul_eq_zero.mp (show (n:ℝ) * b (J x) (J x) = 0 from ?_)).resolve_left np.ne'
    rw [← resolution b A h.pos]
    apply sum_eq_zero
    intro k hk
    have z : amplitude n k j * bend n k j * m k = 0 := by
      apply le_antisymm _ (low k)
      apply le_trans (single_le_sum (f:=fun i => amplitude n i j * bend n i j * m i)
        (fun i _ => low i) hk)
      rw [← iden]
      exact mul_nonpos_of_nonneg_of_nonpos np.le (not_lt.mp high)
    unfold J
    rw [(scalar h j k _ _).1,(scalar h j k _ _).2.1]
    rcases mul_eq_zero.mp z with w|w
    · simp [(product h.pos k j).2.1 w]
    unfold m at w
    simp [w]
  exact ⟨null,fun y => neg_eq_zero.mp (by rw [← square,null,map_zero,map_zero])⟩

end Frontier.RudolphTrace8J
end
