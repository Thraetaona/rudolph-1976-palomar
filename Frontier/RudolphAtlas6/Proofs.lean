module

public import Frontier.RudolphAtlas6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphAtlas6
open Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Module Finset
open Frontier.RudolphBranches6
open scoped Classical

theorem eulerFormula : Euler_Stmt := by
  intro D
  have hn : (D.n : ℤ) ≠ 0 := by have := D.nontrivial; omega
  have r (i : Fin D.count) :
      2 * (∑ j, ((D.b i).d : ℤ) * D.res i j) = (D.n : ℤ) * (D.n - ((D.b i).d : ℤ)) := by
    have a : 2 * ∑ j, (D.res i j : ℤ) = D.n * (((D.b i).e : ℤ) - 1) :=
      residues D.nontrivial D.generator (place D i)
    rw [← mul_sum,mul_left_comm,a,← (show ((D.b i).d : ℤ) * (D.b i).e = D.n by
      exact_mod_cast (D.b i).size)]
    ring
  have sum : 2 * ∑ j, (D.degree j : ℤ) = D.count * (D.n : ℤ) - ∑ i, ((D.b i).d : ℤ) := by
    have row (j) : (D.n : ℤ) * D.degree j = ∑ i, ((D.b i).d : ℤ) * D.res i j := by
      exact_mod_cast (residue D j).1
    apply mul_left_cancel₀ hn
    rw [mul_left_comm,mul_sum]
    simp only [row]
    rw [sum_comm,mul_sum]
    simp only [r]
    simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  let z : Fin D.n := ⟨0,by have := D.nontrivial; omega⟩
  have eq (j : Fin D.n) : j.val = 0 ↔ j = z :=
    ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
  have line (j : Fin D.n) := (residue D j).2.2
  simp only [line,eq,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true]
  unfold euler
  linarith

theorem laws : Atlas_Stmt := by
  intro D
  refine ⟨eulerFormula D,?_,?_⟩
  · intro j hj
    rw [Data.mult,ite_eq_left hj]
    exact ⟨LinearMap.id,Function.injective_id⟩
  intro j hj
  apply RudolphJets6.realize _ _ _ _ (principal D j).2.1
  have delta : ((∑ i, (D.pole i j).toNat : ℕ) : ℤ) -
      ((∑ i, (-D.pole i j).toNat : ℕ) : ℤ) = (D.degree j : ℤ) := by
    rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    simp only [Int.toNat_sub_toNat_neg]
    exact (principal D j).2.2
  have rr := (residue D j).2.2
  rw [ite_eq_right hj] at rr
  omega

end Frontier.RudolphAtlas6
end
