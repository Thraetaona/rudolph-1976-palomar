module

public import Frontier.RudolphLabels9A.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Set Topology Filter
open scoped Classical OnePoint unitInterval
open Frontier.RudolphPhase Frontier.RudolphPatternChart Frontier.RudolphSingular
  Frontier.RudolphTiles8Sphere Frontier.RudolphTiles8Lift Frontier.RudolphTiles8Pair
  Frontier.RudolphStar8 Frontier.RudolphFold8 Frontier.RudolphMesh8 Frontier.RudolphBridge8
  Frontier.RudolphCount8 Frontier.RudolphCaps5Glue
namespace Frontier.RudolphLabels9

theorem cis_neg (t : ℝ) : cis (-t) = (cis t)⁻¹ := by
  rw [← zero_sub,cis_sub,cis_zero,one_div]

theorem rootStep {m : ℕ} (hm : 0 < m) (s : Bool) : IsPrimitiveRoot (step s m : ℂ) m := by
  have g : IsPrimitiveRoot (cis (1 / (m:ℝ)) : ℂ) m := by
    change IsPrimitiveRoot (Circle.exp ((1/(m:ℝ)) * (2*Real.pi)) : ℂ) m
    rw [Circle.coe_exp]
    push_cast
    convert Complex.isPrimitiveRoot_exp m hm.ne' using 2
    ring
  cases s
  · change IsPrimitiveRoot (cis (-(1 / (m:ℝ))) : ℂ) m
    rw [cis_neg,Circle.coe_inv]
    exact g.inv
  exact g

theorem wheel : Wheel_Stmt := by
  intro ι A u S θ s m z b hm hb ne inj root spin act
  let ξ : ℂ := step s m
  have pr : IsPrimitiveRoot ξ m := rootStep hm s
  let _ : NeZero m := ⟨hm.ne'⟩
  have nz (i) (hi : i ∈ S) : z i ≠ 0 := fun h => hb (by rw [← root i hi,h,zero_pow hm.ne'])
  have walk (i) (hi : i ∈ S) (j : ℕ) :
      (A^j) i ∈ S ∧ z ((A^j) i) = ξ^j * z i := by
    induction j with
    | zero => simpa using hi
    | succ j ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      refine ⟨(spin _ ih.1).1,?_⟩
      rw [(spin _ ih.1).2,ih.2,pow_succ',mul_assoc]
  obtain ⟨i,hi⟩ := ne
  have eq : (Finset.range m).image (fun j => (A^j) i) = S := by
    ext k
    constructor
    · rintro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact (walk i hi j).1
    intro hk
    obtain ⟨j,hj,ej⟩ := pr.eq_pow_of_pow_eq_one
      (show (z k / z i)^m = 1 by rw [div_pow,root i hi,root k hk,div_self hb])
    refine Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,inj (walk i hi j).1 hk ?_⟩
    rw [(walk i hi j).2,ej,div_mul_cancel₀ _ (nz i hi)]
  have card : S.card = m := by
    rw [← eq,Finset.card_image_iff.mpr,Finset.card_range]
    intro j hj k hk e
    apply pr.pow_inj (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
    apply mul_right_cancel₀ (nz i hi)
    rw [← (walk i hi j).2,← (walk i hi k).2,show (A^j) i = (A^k) i from e]
  have rat : (cis (-θ) : ℂ) ^ m = 1 := by
    apply mul_right_cancel₀ hb
    rw [one_mul,← root i hi,← mul_pow,← (act i hi).2,root _ (act i hi).1,root i hi]
  obtain ⟨k,hk,ek⟩ := pr.eq_pow_of_pow_eq_one rat
  refine ⟨card,k,by rw [card]; exact hk,?_,?_,?_⟩
  · intro j hj
    apply inj (act _ hj).1 (walk _ hj k).1
    rw [(act _ hj).2,(walk _ hj k).2,ek]
  · intro j hj a
    rw [card,← pr.pow_eq_one_iff_dvd]
    constructor
    · intro h
      apply mul_right_cancel₀ (nz j hj)
      rw [← (walk _ hj a).2,h,one_mul]
    intro h
    apply inj (walk _ hj a).1 hj
    rw [(walk _ hj a).2,h,one_mul]
  rw [card]
  have ek' : (step s m)^k = cis (-θ) := Subtype.ext (by rw [Circle.coe_pow]; exact ek)
  rw [step,turn_pow] at ek'
  have e : cis (θ - sense (!s) (k / (m:ℝ))) = 1 := by
    rw [cis_sub];apply div_eq_one.mpr
    have e : θ = -(-θ) := (neg_neg θ).symm
    calc
      _ = cis (-(-θ)) := congrArg cis e
      _ = _ := by rw [cis_neg,← ek',← cis_neg];congr 1;cases s <;> simp [sense] <;> ring
  obtain ⟨j,hj⟩ := integer.mp e
  exact ⟨j,by linarith⟩

end Frontier.RudolphLabels9
end
