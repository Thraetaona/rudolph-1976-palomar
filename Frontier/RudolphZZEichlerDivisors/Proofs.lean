module

public import Frontier.RudolphZZEichlerDivisors.Statements
public import Frontier.RudolphZZEichler.Proofs
public import Mathlib.Tactic.LinearCombination

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphEichlerDivisors
open Frontier.RudolphEichler Finset Module

noncomputable section

theorem estimate : Estimate_Stmt := by
  intro g m pos neg a
  have dim (k : ℕ) : finrank ℂ (Vec k) = k := by simp [Vec]
  have x := a.residue.finrank_range_add_finrank_ker
  have y := a.parts.finrank_range_add_finrank_ker
  have z := a.jet.finrank_range_add_finrank_ker
  have reg := Submodule.finrank_mono a.regular
  have mer := Submodule.finrank_mono a.meromorphic
  have inj := LinearMap.finrank_le_finrank_of_injective a.pullInj
  have rb := (LinearMap.range a.residue).finrank_le
  have jb := (LinearMap.range a.jet).finrank_le
  rw [LinearMap.finrank_range_of_inj a.holInj] at reg
  rw [finrank_self] at rb
  simp only [dim] at x y z reg inj jb
  omega

theorem residues : Residues_Stmt := by
  intro n ζ hn hz p
  have hd : 0 < p.d := by
    by_contra! e
    have := p.size
    rw [Nat.eq_zero_of_le_zero e,zero_mul] at this
    omega
  have he : 0 < p.e := by
    by_contra! e
    have := p.size
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at this
    omega
  let f : Fin p.d × Fin p.e ≃ Fin n := finProdFinEquiv.trans (finCongr p.size)
  have step (x : Fin p.d) (y : Fin p.e) :
      inverseTurn p.angle ^ (p.residue (f (x,y))).val = ζ ^ (y.val * p.d) := by
    rw [← p.action, ← pow_mul]
    have e : (f (x,y)).val = y.val + p.e * x.val := finProdFinEquiv_apply_val (x,y)
    rw [e,add_mul,pow_add,show p.e * x.val * p.d = n * x.val by rw [mul_comm _ p.d,← mul_assoc,p.size],
      pow_mul ζ n,hz.pow_eq_one,one_pow,mul_one]
  have row (x : Fin p.d) :
      (∑ y : Fin p.e, ((p.residue (f (x,y))).val : ℤ)) =
      ∑ j : Fin p.e, (j.val : ℤ) := by
    let u := fun y : Fin p.e => p.residue (f (x,y))
    have lt (y : Fin p.e) : y.val * p.d < n := by
      exact (Nat.mul_lt_mul_of_pos_right y.isLt hd).trans_eq ((mul_comm _ _).trans p.size)
    have inj : Function.Injective u := by
      intro i j hij
      have e : ζ ^ (i.val * p.d) = ζ ^ (j.val * p.d) := by
        rw [← step x i,← step x j]
        change inverseTurn p.angle ^ (u i).val = inverseTurn p.angle ^ (u j).val
        rw [hij]
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (hz.pow_inj (lt _) (lt _) e))
    exact Equiv.sum_comp (Equiv.ofBijective u ⟨inj,Finite.injective_iff_surjective.mp inj⟩)
      (fun j => (j.val : ℤ))
  have tri : (∑ j : Fin p.e, (j.val : ℤ)) * 2 = (p.e : ℤ) * ((p.e : ℤ) - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℤ))]
    have t := congrArg (fun z : ℕ => (z : ℤ)) (sum_range_id_mul_two p.e)
    simpa only [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,Nat.cast_sub he,Nat.cast_one] using t
  rw [← Equiv.sum_comp f (fun j => ((p.residue j).val : ℤ)),Fintype.sum_prod_type]
  simp only [row, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : (p.d : ℤ) * p.e = n := by exact_mod_cast p.size
  rw [← h]
  linear_combination (p.d : ℤ) * tri

private theorem degree (A : Atlas) (j : Fin A.n) :
    (A.n : ℤ) * (∑ p, (A.place p).pole j) =
      ∑ p, ((A.place p).d : ℤ) * ((A.place p).residue j).val := by
  rw [← sub_zero ((A.n : ℤ) * _), ← A.principal j, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  have h : ((A.place p).d : ℤ) * (A.place p).e = A.n := by
    exact_mod_cast (A.place p).size
  rw [(A.place p).division, ← h]
  ring

private theorem bound (A : Atlas) (j : Fin A.n) :
    (A.genus : ℤ) - 1 + (if j.val = 0 then 1 else 0) + (∑ p, (A.place p).pole j) ≤ A.mult j := by
  split
  next hj =>
    have rot (p : Fin A.count) : ((A.place p).residue j).val = 0 := by
      have e := (A.place p).action j
      rw [hj,pow_zero,one_pow] at e
      have lt := ((A.place p).residue j).isLt
      apply (A.place p).primitive.pow_inj lt (Nat.zero_lt_of_lt lt)
      rw [pow_zero]
      exact e.symm
    have d := degree A j
    simp only [rot,Nat.cast_zero,mul_zero,sum_const_zero] at d
    have ne : (A.n : ℤ) ≠ 0 := by have h := A.nontrivial; omega
    have nil := (mul_eq_zero.mp d).resolve_left ne
    obtain ⟨f,inj⟩ := A.descend j hj
    have b := LinearMap.finrank_le_finrank_of_injective inj
    simp only [Vec,finrank_pi,Fintype.card_fin] at b
    omega
  next hj =>
    obtain ⟨r⟩ := A.jets j hj
    have h := estimate _ _ _ _ r
    rw [Nat.cast_sum,Nat.cast_sum,add_sub_assoc,← sum_sub_distrib] at h
    simp only [Int.toNat_sub_toNat_neg] at h
    simpa only [add_zero] using h

private theorem totalDegree (A : Atlas) :
    2 * (∑ j, ∑ p, (A.place p).pole j) =
      (A.count : ℤ) * A.n - (∑ p, ((A.place p).d : ℤ)) := by
  have ne : (A.n : ℤ) ≠ 0 := by have h := A.nontrivial; omega
  apply mul_left_cancel₀ ne
  have r : (A.count : ℤ) * A.n = (∑ _ : Fin A.count, (A.n : ℤ)) := by simp
  rw [r, ← sum_sub_distrib,mul_left_comm,mul_sum]
  simp only [degree]
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  let p := A.place i
  have h : (p.d : ℤ) * p.e = A.n := by exact_mod_cast p.size
  rw [← mul_sum,mul_left_comm,residues A.nontrivial A.generator]
  change (p.d : ℤ) * ((A.n : ℤ) * ((p.e : ℤ) - 1)) = (A.n : ℤ) * ((A.n : ℤ) - p.d)
  rw [← h]
  ring

theorem multiplicity : Multiplicity_Stmt := by
  intro A j
  have lower := fun i (_ : i ∈ (univ : Finset (Fin A.n))) => bound A i
  symm
  apply ((sum_eq_sum_iff_of_le lower).mp _) j (mem_univ _)
  have e : (∑ i : Fin A.n, (if i.val = 0 then (1 : ℤ) else 0)) = 1 := by
    let z : Fin A.n := ⟨0, Nat.zero_lt_of_lt A.nontrivial⟩
    have eq (i : Fin A.n) : i.val = 0 ↔ i = z := by change i.val = z.val ↔ i = z; exact Fin.ext_iff.symm
    simp only [eq,sum_ite_eq',mem_univ,ite_true]
  simp only [sum_add_distrib,e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination totalDegree A + (A.n : ℤ) * A.base - A.cover

def Atlas.curve (A : Atlas) : Curve where
  n := A.n
  nontrivial := A.nontrivial
  ζ := A.ζ
  generator := A.generator
  genus := A.genus
  count := A.count
  place := A.place
  mult := A.mult
  principal := A.principal
  rr := multiplicity A

theorem divisorCharacter : DivisorCharacter_Stmt := by
  intro A
  exact character A.curve

end
end Frontier.RudolphEichlerDivisors
