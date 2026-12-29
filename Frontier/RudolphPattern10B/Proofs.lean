module

public import Frontier.RudolphPattern10B.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
  Frontier.RudolphTiles8 Frontier.RudolphTiles8Rims Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphBookSatellite Frontier.RudolphWide9
open scoped Classical ComplexConjugate

namespace Frontier.RudolphPattern10B
open Frontier.RudolphPattern10A

variable {p q : ℕ}

theorem longProd (σ : Bool) (x y : Circle) :
    longitude σ (x*y) = longitude σ x * longitude σ y := by
  cases σ <;> simp [longitude,mul_comm]

theorem longTwice (σ : Bool) (z : Circle) :
    longitude σ (longitude σ z) = z := by cases σ <;> simp [longitude]

theorem signed (σ : Bool) (z : Circle) :
    view σ (z:ℂ) = (longitude σ z:ℂ) := by
  have h := viewed σ (longitude σ z)
  rwa [longTwice] at h

theorem nearMove (hp : 0 < p) (hq : 0 < q) (σ : Bool) (t : ℝ) (u z : Circle) :
    spin p q t (near p q σ u z) = near p q σ (cis t * u) (nearShift p q σ t * z) := by
  rw [near,near,location,location,← (rotation p q hp hq t _).2]
  apply congrArg (normal p q)
  simp only [roll,nearShift,Nat.cast_mul,mul_inv,inv_inv,longProd,longTwice,
    Circle.coe_mul,mul_one_div,mul_left_comm]

theorem farMove (p q : ℕ) (R : ℝ) (σ : Bool) (t : ℝ) (b z : Circle) :
    spin p q t (far R σ b z) = far R σ (cis (t/p)*b) (farShift q σ t * z) := by
  simp only [spin,far,farShift,longProd,longTwice,Circle.coe_mul,mul_left_comm]

theorem sheetMove (hp : 0 < p) (hq : 0 < q) (R : ℝ) (σ : Bool) (t : ℝ) (u : Circle)
    (x : Point) (hx : x ∈ sheet R p q u) :
    spin p q t x ∈ sheet R p q (cis t * u) ∧
      view σ (proj p q (spin p q t x)) = view σ (proj p q x) := by
  have nz := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hx.1.2)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,invariant hp hq σ t x⟩
  · change ‖(cis (t/p):ℂ)*x.2‖ ≤ R
    rw [norm_mul,Circle.norm_coe,one_mul]
    exact hx.1.1
  · change 1/2 ≤ ‖value p q (spin p q t x)‖
    rw [spin_value hp hq,norm_mul,Circle.norm_coe,one_mul]
    exact hx.1.2
  rw [spin_value hp hq,direction_mul _ nz,hx.2]

theorem motion : Motion_Stmt := by
  intro p q hp hq R σ t u b z
  refine ⟨sheetMove hp hq R σ t u,fun h => ?_,nearMove hp hq σ t u z,
    farMove p q R σ t b z,fun w => ⟨?_,?_⟩⟩
  · rw [mul_pow,turn_div _ hp,h]
  · have e : ((nearShift p q σ t):ℂ)^(p*q) = (view σ (cis t:ℂ))⁻¹ := by
      unfold nearShift
      rw [show ((longitude σ (cis (t/((p*q:ℕ):ℝ))))⁻¹:Circle).val =
        ((longitude σ (cis (t/((p*q:ℕ):ℝ)))):ℂ)⁻¹ by simp,
        ← signed,inv_pow,← map_pow,← Circle.coe_pow,turn_div _ (Nat.mul_pos hp hq)]
    rw [mul_pow,e,RudolphPattern10A.small,RudolphPattern10A.small,Circle.coe_mul,map_mul,map_mul,map_mul]
    have n : view σ (cis t:ℂ) ≠ 0 := by rw [signed]; exact Circle.coe_ne_zero _
    field_simp
  have e : (farShift q σ t:ℂ)^q = view σ (cis t:ℂ) := by
    rw [farShift,← signed,← map_pow,← Circle.coe_pow,turn_div _ hq]
  rw [mul_pow,e,big,big,Circle.coe_mul,mul_pow,← Circle.coe_pow,turn_div _ hp,
    map_mul,map_mul,map_mul,mul_inv,mul_inv]
  have n : view σ (cis t:ℂ) ≠ 0 := by rw [signed]; exact Circle.coe_ne_zero _
  field_simp

theorem times : Times_Stmt := by
  intro p q hp hq n hn σ t d
  refine ⟨?_,?_,by rw [div_div]⟩
  · rw [nearShift,Nat.cast_mul,(endpoints p q d σ outerRim).2 rfl]
    cases σ
    · change ((cis _)⁻¹)⁻¹ = (cis ((t/n) * (-(1/(p*q:ℝ)))))⁻¹
      rw [inv_inv,mul_neg,mul_one_div,← zero_sub,cis_sub,cis_zero,one_div,inv_inv]
    change (cis _)⁻¹ = (cis ((t/n) * (1/(p*q:ℝ))))⁻¹
    rw [mul_one_div]
  rw [farShift]
  congr 2
  field_simp

end Frontier.RudolphPattern10B
end
