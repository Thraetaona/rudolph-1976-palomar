module

public import Frontier.RudolphBookSlots.Statements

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

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate

open Frontier.RudolphSignedBook Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing
open Frontier.RudolphCapPage

open Frontier.RudolphBookScale Frontier.RudolphBookTrace Frontier.RudolphBookSum
open Frontier.RudolphFilled

open Frontier.RudolphBookActual
namespace Frontier.RudolphBookSlots

variable {n : ℕ}

theorem root (hn : 0 < n) {z : Circle} (h : z^n = 1) :
    ∃ j : Fin n, cis (j.val/(n:ℝ)) = z := by
  obtain ⟨x,hx⟩ := Circle.exp_surjective z
  let t := x/(2*Real.pi)
  have eq : cis t = z := by
    change Circle.exp (x/(2*Real.pi) * (2*Real.pi)) = _
    rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
    exact hx
  rw [← eq,turn_pow] at h
  obtain ⟨m,hm⟩ := integer.mp h
  let j : Fin n := ⟨(m % n).toNat,by
    have lo := Int.emod_nonneg m (by positivity : (n:ℤ) ≠ 0)
    have hi := Int.emod_lt_of_pos m (by positivity : 0 < (n:ℤ))
    omega⟩
  have h1 : (j.val:ℤ) + n * (m/n) = m := by
    dsimp only [j]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
    exact Int.emod_add_mul_ediv _ _
  have h2 : (j.val:ℝ) + n * ((m/(n:ℤ):ℤ):ℝ) = m := by exact_mod_cast h1
  have he : (j.val:ℝ)/n + ((m/(n:ℤ):ℤ):ℝ) = t := by
    field_simp
    linarith
  refine ⟨j,?_⟩
  rw [← eq,← he,cis_add,cis_int,mul_one]

theorem distinct (hn : 0 < n) {i j : Fin n}
    (e : cis (i.val/(n:ℝ)) = cis (j.val/(n:ℝ))) : i = j := by
  have h : cis (i.val/(n:ℝ) - j.val/n) = 1 := by rw [cis_sub,e,div_self']
  obtain ⟨m,hm⟩ := integer.mp h
  rw [div_sub_div_same,div_eq_iff (by positivity)] at hm
  have ni : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have nj : (j.val:ℝ) < n := by exact_mod_cast j.isLt
  have a : (-1:ℝ) < m := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ n)
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have b : (m:ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ n)
    linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have k : m = 0 := by
    have : (-1:ℤ) < m := by exact_mod_cast a
    have : m < (1:ℤ) := by exact_mod_cast b
    omega
  rw [k,Int.cast_zero,zero_mul,sub_eq_zero] at hm
  exact Fin.ext (by exact_mod_cast hm)

theorem slots : Slots_Stmt := by
  intro n hn c
  obtain ⟨x,hx⟩ := Circle.exp_surjective c⁻¹
  let d := cis (x/(2*Real.pi)/n)
  have hd : d^n = c⁻¹ := by
    rw [show d = _ from rfl,turn_div _ hn]
    change Circle.exp (x/(2*Real.pi) * (2*Real.pi)) = _
    rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
    exact hx
  let f := fun i : Fin n => cis (i.val/(n:ℝ)) * d
  have one (j) : c * f j ^ n = 1 := by
    have h : cis j.val = 1 := by exact_mod_cast cis_int j.val
    rw [show f j = _ from rfl,mul_pow,turn_div _ hn,h,one_mul,hd,mul_inv_cancel]
  have inj : Function.Injective f := fun _ _ e => distinct hn (mul_right_cancel e)
  have onto (z : Circle) (hz : c * z^n = 1) : ∃ j, f j = z := by
    have he : z^n = d^n := mul_left_cancel (hz.trans (by rw [hd,mul_inv_cancel]))
    obtain ⟨j,hj⟩ := root (z := z/d) hn (by rw [div_pow,he,div_self'])
    exact ⟨j,(div_eq_iff_eq_mul.mp hj.symm).symm⟩
  have e1 : cis 1 = 1 := by simpa using cis_int 1
  have hstep (j) : ∃ i, f i = cis (1/(n:ℝ)) * f j := by
    apply onto
    rw [mul_pow,turn_div _ hn,e1,one_mul,one]
  choose s hs using hstep
  have turn (k : ℕ) (j) : f (s^[k] j) = cis (k/(n:ℝ)) * f j := by
    induction k with
    | zero => simp [cis_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply',hs,ih,← mul_assoc,← cis_add,Nat.cast_succ,
        add_comm (k:ℝ),add_div]
  refine ⟨f,s,one,inj,onto,turn,?_,?_⟩
  · intro j
    apply inj
    rw [turn,div_self (by positivity : (n:ℝ) ≠ 0),e1,one_mul]
  intro i j
  have he : f j ^ n = f i ^ n := mul_left_cancel ((one j).trans (one i).symm)
  obtain ⟨k,hk⟩ := root (z := f j / f i) hn (by rw [div_pow,he,div_self'])
  refine ⟨k.val,inj ?_⟩
  rw [turn,hk,div_mul_cancel]

end Frontier.RudolphBookSlots
end
