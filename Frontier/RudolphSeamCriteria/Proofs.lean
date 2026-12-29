module

public import Frontier.RudolphSeamCriteria.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamCriteria
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphSeamLines Frontier.RudolphYLine Frontier.RudolphXTurn
variable {N p : ℕ} [Fact p.Prime] {D : Forest N}
  {k V C : Type} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup C] [Module (ZMod p) C] {f : (Fin N → k) →ₗ[k] V} {z : Fin N → C}

theorem criteria : Criteria_Stmt := by
  intro N p inst D k V C _ _ _ _ _ f z cl bound cop s r nz i low j
  have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hodd : Odd p := inst.out.odd_of_ne_two (by omega)
  have prod : 2*((p-1)/2) = p-1 := by
    obtain ⟨m,hm⟩ := hodd
    omega
  have half : mid p = (((p-1)/2:ℕ):ℝ) / p := by
    have eq := congrArg (fun a : ℕ => (a:ℝ)) prod
    rw [Nat.cast_mul,Nat.cast_two,Nat.cast_sub (by omega),Nat.cast_one] at eq
    unfold mid
    rw [←eq,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  have signs (h : j ∈ returning D f i) :
      0 < residue p i j ∧ residue p i j < p ∧
      ((p-1)/2) • z i = residue p i j • z j ∧
      displacement D f i j p = (residue p i j : ℝ) / p := by
    obtain ⟨_,zj,lab⟩ := cl.signs i low j h
    unfold displacement residue
    rw [if_congr lab rfl rfl,half]
    by_cases same : j = i
    · rw [ite_eq_left same,ite_eq_left same,same]
      exact ⟨by omega, by omega,rfl,rfl⟩
    rw [ite_eq_right same] at zj
    rw [ite_eq_right same,ite_eq_right same,zj]
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [← Nat.cast_smul_eq_nsmul (ZMod p),← Nat.cast_smul_eq_nsmul (ZMod p),
        Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,neg_smul,smul_neg,neg_neg]
    · rw [Nat.cast_sub (by omega),sub_div,div_self hp]
  refine ⟨?_,signs⟩
  constructor
  · intro h
    have dv := (Finset.mem_filter.mp h).2.2
    refine ⟨dv.trans (dvd_mul_left _ _),s * residue p i j,?_⟩
    rw [mul_smul,mul_smul,(signs h).2.2.1]
  · rintro ⟨dv,n,eq⟩
    have halfNz : (((p-1)/2:ℕ) : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have factor : ((s*((p-1)/2):ℕ): ZMod p) ≠ 0 := by
      rw [Nat.cast_mul]
      exact mul_ne_zero nz halfNz
    rw [←Nat.cast_smul_eq_nsmul (ZMod p),←Nat.cast_smul_eq_nsmul (ZMod p)] at eq
    have nn : (n:ZMod p) ≠ 0 := by
      intro bad
      rw [bad,zero_smul] at eq
      exact (smul_eq_zero.mp eq).elim factor (cl.nonzero i)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cl.lines i j).mpr ?_,
      ((cop j).pow_right _).dvd_of_dvd_mul_left dv⟩
    refine ⟨(n:ZMod p)⁻¹ * ((s*((p-1)/2):ℕ): ZMod p),mul_ne_zero (inv_ne_zero nn) factor,?_⟩
    rw [mul_smul,eq,inv_smul_smul₀ nn]

end
end Frontier.RudolphSeamCriteria
