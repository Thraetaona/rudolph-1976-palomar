module

public import Frontier.RudolphXTurn.Statements
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphXTurn
open Frontier.RudolphTowers Frontier.RudolphWinding

theorem prime : Prime_Stmt := by
  intro S h
  let _ : NeZero S := ⟨h⟩
  exact Nat.forall_exists_prime_gt_and_eq_mod (IsUnit.neg (isUnit_one : IsUnit (1:ZMod S))) 3

theorem rotation : Rotation_Stmt := by
  intro V _ ℓ S s r a b hm dvd co ha hb lift
  have mod : ℓ^(2*r) ≡ 1 [MOD S] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,hm,pow_mul]
    simp
  obtain ⟨m,eqn⟩ := Nat.modEq_iff_dvd.mp mod
  have step : (ℓ^(2*r)) • a = a := by
    have z := congrArg (fun z : ℤ => z • a) eqn
    rw [sub_smul,mul_comm (S:ℤ),mul_smul,natCast_zsmul,natCast_zsmul,
      natCast_zsmul,ha,smul_zero,one_smul] at z
    exact (sub_eq_zero.mp z).symm
  have sa : s • a = 0 := by
    obtain ⟨m,rfl⟩ := dvd
    rw [mul_comm,mul_smul,ha,smul_zero]
  have e : ℓ • (b-a) = 0 := by
    rw [smul_sub,lift,pow_succ',mul_smul,step,sub_self]
  have f : s • (b-a) = 0 := by rw [smul_sub,hb,sa,sub_self]
  obtain ⟨x,y,eq⟩ := co.isCoprime
  have z := congrArg (fun n : ℤ => n • (b-a)) eq
  rw [add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,e,f,
    smul_zero,smul_zero,add_zero,one_smul] at z
  exact sub_eq_zero.mp z.symm

theorem gap : Gap_Stmt := by
  intro n D ord h i
  have p := h.size i
  have six : (6:ℝ) ≤ (D.p i:ℝ)*D.q i := by
    exact_mod_cast Nat.mul_le_mul p.1 (show 3 ≤ D.q i by omega)
  have pos : 0 < (D.p i:ℝ)*D.q i := by linarith
  have small : (1:ℝ)/((D.p i:ℝ)*D.q i) ≤ 1/6 := by
    rw [div_le_div_iff₀ pos (by norm_num)]
    linarith
  have nz := one_div_pos.mpr pos
  dsimp only [turns,Forest.outgoing]
  rcases h.step i with ⟨_,start⟩ | ⟨j,_,_,lt,start,_⟩
  · cases hs : D.positive (D.root i) <;>
      simp only [start,Bool.false_eq_true,↓reduceIte,Int.cast_one,Int.cast_zero,Nat.cast_one,
        Nat.cast_mul,Int.cast_neg,neg_div,zero_div] <;> exact ⟨by linarith,by linarith,by linarith⟩
  have less : (D.p j:ℝ) * ((D.p i:ℝ)*D.q i) < D.q j := by exact_mod_cast lt
  have pj : 0 < (D.p j : ℝ) := by
    exact_mod_cast (show 0 < D.p j by have := h.size j; omega)
  have qj : 0 < (D.q j : ℝ) := by
    exact_mod_cast (show 0 < D.q j by have := h.size j; omega)
  have low := div_pos pj qj
  have high : (D.p j:ℝ)/D.q j < 1/((D.p i:ℝ)*D.q i) := by
    rw [div_lt_div_iff₀ qj pos,one_mul]
    exact less
  cases hs : D.positive (D.root i) <;>
    simp only [start,hs,Bool.false_eq_true,↓reduceIte,Int.cast_one,Int.cast_natCast,
      Nat.cast_mul,Int.cast_neg,neg_div] <;> exact ⟨by linarith,by linarith,by linarith⟩

private lemma anti (x y : ℝ) (l : 0 < x) (m : x < y) (u : y < 1) :
    Real.cot (Real.pi*y) < Real.cot (Real.pi*x) := by
  have π := Real.pi_pos
  have sx := Real.sin_pos_of_pos_of_lt_pi (mul_pos π l)
    (show Real.pi*x < Real.pi by simpa using mul_lt_mul_of_pos_left (m.trans u) π)
  have sy := Real.sin_pos_of_pos_of_lt_pi (mul_pos π (l.trans m))
    (show Real.pi*y < Real.pi by simpa using mul_lt_mul_of_pos_left u π)
  have sd := Real.sin_pos_of_pos_of_lt_pi (mul_pos π (sub_pos.mpr m))
    (show Real.pi*(y-x) < Real.pi by
      simpa using mul_lt_mul_of_pos_left (show y-x < 1 by linarith) π)
  rw [mul_sub,Real.sin_sub] at sd
  rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin,div_lt_div_iff₀ sy sx]
  linarith

theorem local_sign : Local_Stmt := by
  intro n D ord h i ℓ hℓ t ht
  have e : (3:ℝ) < ℓ := by exact_mod_cast hℓ
  have pos : 0 < 2*(ℓ:ℝ) := by linarith
  have l : 1/3 < mid ℓ := by
    rw [mid,lt_div_iff₀ pos]
    linarith
  have r : mid ℓ < 2/3 := by
    rw [mid,div_lt_iff₀ pos]
    linarith
  have b : 1/3 < t ∧ t < 2/3 := by rcases ht with ht|ht <;> constructor <;> linarith
  have g := gap D ord h i
  dsimp only at g ⊢
  unfold localValue
  by_cases hs : D.positive (D.root i) = true
  · rw [ite_eq_left hs] at g ⊢
    refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,sub_pos.mpr ?_⟩
    exact anti _ _ (by linarith) (by linarith) (by linarith)
  · rw [ite_eq_right hs] at g ⊢
    refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,sub_neg.mpr ?_⟩
    exact anti _ _ (by linarith) (by linarith) (by linarith)

end Frontier.RudolphXTurn
