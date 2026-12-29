module

public import Frontier.RudolphTiles8Rims.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
open scoped Classical

open Frontier.RudolphSingular
open scoped unitInterval
open Frontier.RudolphCaps5Arcs Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphTiles8
open scoped ComplexConjugate
namespace Frontier.RudolphTiles8Rims

theorem viewed (s : Bool) (z : Circle) : view s (longitude s z : ℂ) = z := by
  cases s
  · change conj (z⁻¹:Circle).val = _
    rw [Circle.coe_inv_eq_conj,starRingEnd_self_apply]
  rfl

theorem turns (r : ℕ) (t : ℝ) :
    (cis (winding r true * t):ℂ) = (cis t:ℂ)^r ∧
    (cis (winding r false * t):ℂ) = ((cis t:ℂ)^r)⁻¹ := by
  have a : cis (winding r true * t) = cis t ^ r := by
    simp only [winding,ite_true,turn_pow,mul_comm]
  have b : cis (winding r false * t) = (cis t ^ r)⁻¹ := by
    rw [← a,eq_inv_iff_mul_eq_one,← cis_add]
    simp [winding,cis_zero]
  constructor
  · rw [a,Circle.coe_pow]
  rw [b,Circle.coe_inv_eq_conj,← Circle.coe_pow]
  exact Circle.coe_inv_eq_conj _ |>.symm.trans (by simp)

theorem rims : Rims_Stmt := by
  intro p q hp hq r s a t
  obtain ⟨_,normalEq,edgeEq⟩ := orbit hp hq
  have small : ‖(1/2:ℂ)*(a:ℂ)‖ ≤ 1/2 := by norm_num
  have rad : (outerRim.val : ℂ) = 1/2 := by norm_num [outerRim]
  constructor
  · rw [location,rad,normalEq _ _ small,map_add,map_one,map_div₀,map_pow,viewed,
      (turns r t).2,inv_pow,div_inv_eq_mul,← pow_mul]
  rw [edgeEq,map_div₀,map_pow (view s) (longitude s (cis (winding r true * t)):ℂ),
    viewed,(turns r t).1,inv_div,pow_mul]

theorem invariant : Invariant_Stmt := by
  intro p q hp hq s t x
  exact congrArg (view s) ((orbit hp hq).1 t x)

end Frontier.RudolphTiles8Rims
end
