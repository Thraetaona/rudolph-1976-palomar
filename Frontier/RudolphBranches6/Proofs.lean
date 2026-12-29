module

public import Frontier.RudolphBranches6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphBranches6
open Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Module Finset
open scoped Classical

theorem residue : Residue_Stmt := by
  intro D j
  have hn := D.nontrivial
  have modEq : D.weight j ≡ (∑ i, (D.b i).d * (D.step i).val) * j.val [MOD D.n] := by
    rw [sum_mul]
    apply Nat.ModEq.sum
    intro i _
    rw [mul_assoc]
    have r := (Nat.mod_modEq ((D.step i).val * j.val) (D.b i).e).mul_left' (D.b i).d
    rw [(D.b i).size] at r
    exact r
  have eq : D.n * D.degree j = D.weight j :=
    Nat.mul_div_cancel' ((modEq.dvd_iff dvd_rfl).mpr (dvd_mul_of_dvd_left D.relation _))
  have act (i) : D.res i j < (D.b i).e ∧ (D.ζ ^ j.val) ^ (D.b i).d =
      inverseTurn (D.b i).angle ^ D.res i j := by
    have he := (D.step i).isLt
    refine ⟨Nat.mod_lt _ (by omega),?_⟩
    have key : inverseTurn (D.b i).angle ^ (D.step i).val = D.ζ ^ (D.b i).d :=
      (existsStep D.nontrivial D.ζ D.generator (D.b i)).choose_spec
    have modpow := pow_mod_orderOf (inverseTurn (D.b i).angle) ((D.step i).val * j.val)
    rw [← (D.b i).primitive.eq_orderOf] at modpow
    rw [Data.res,modpow]
    rw [pow_mul,key,← pow_mul,← pow_mul,mul_comm]
  refine ⟨eq,act,?_⟩
  by_cases hj : j.val = 0
  · simp [Data.mult,hj,Data.degree,Data.weight,Data.res]
  have pos : 0 < D.g + D.degree j := by
    by_contra! hm
    obtain ⟨i,hi⟩ := D.connected (by omega) j hj
    have w : (D.b i).d * D.res i j ≤ D.weight j :=
      single_le_sum (f := fun i => (D.b i).d * D.res i j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [show D.degree j = 0 by omega,mul_zero] at eq
    have nz : (D.b i).d ≠ 0 := by intro z; have := (D.b i).size; rw [z,zero_mul] at this; omega
    have z := (Nat.mul_eq_zero.mp (show (D.b i).d * D.res i j = 0 by omega)).resolve_left nz
    have a := (act i).2
    rw [z,pow_zero,← pow_mul,mul_comm] at a
    exact hi ((D.generator.pow_eq_one_iff_dvd _).mp a)
  simp only [Data.mult, ite_eq_right hj]
  omega

theorem principal : Principal_Stmt := by
  intro D j
  have two := D.two
  let x : Fin D.count := ⟨0,by omega⟩
  let y : Fin D.count := ⟨1,by omega⟩
  have sx (i : Fin D.count) : i.val = 0 ↔ i = x := ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
  have sy (i : Fin D.count) : i.val = 1 ↔ i = y := ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
  have sum : (∑ i, D.pole i j) = (D.degree j : ℤ) := by
    simp [Data.pole,sx,sy,sum_sub_distrib]
  refine ⟨?_,sum_pos' (fun _ _ => Nat.zero_le _) ⟨x,mem_univ _,?_⟩,sum⟩
  · have term (i) : ((D.b i).d : ℤ) * D.ord i j =
        D.n * D.pole i j - ((D.b i).d : ℤ) * D.res i j := by
      rw [Data.ord,mul_sub,← mul_assoc,← Nat.cast_mul,(D.b i).size]
    simp only [term,sum_sub_distrib,← mul_sum,sum]
    exact sub_eq_zero.mpr (by exact_mod_cast (residue D j).1)
  · simp [x,Data.pole]

end Frontier.RudolphBranches6
end
