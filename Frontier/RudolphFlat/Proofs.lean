module

public import Frontier.RudolphFlat.Statements
public import Frontier.RudolphCompact.Proofs
public import Frontier.RudolphSmooth.Sanity

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFlat
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphSmoothBoundary
  Frontier.RudolphCompact Frontier.RudolphCircle Set
open scoped unitInterval
noncomputable section

private theorem nz (x : X) : 0 < ‖x.val.2‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hx := x.property.1
  change Complex.normSq x.val.1 + Complex.normSq x.val.2 ≤ 1 at hx
  rw [h,map_zero,add_zero,Complex.normSq_eq_norm_sq] at hx
  exact x.property.2 ⟨x.val.1,show ‖x.val.1‖ ≤ 1 by nlinarith [norm_nonneg x.val.1],
    Prod.ext rfl h.symm⟩

private def unit : C(X,Circle) where
  toFun x := ⟨‖x.val.2‖⁻¹ • x.val.2,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (nz x).ne'])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((continuous_snd.comp continuous_subtype_val).norm.inv₀ (fun x => (nz x).ne')).smul
      (continuous_snd.comp continuous_subtype_val))

private def back (b : Bool) : C(X,Circle) where
  toFun x := wind b (unit x)
  continuous_toFun := by cases b <;> simp [wind] <;> fun_prop

private lemma twice (b : Bool) (z : Circle) : wind b (wind b z) = z := by
  cases b <;> simp [wind]

private lemma recovers (b : Bool) (z : Circle) : back b (normal b z) = z := by
  have h : unit (normal b z) = wind b z := by
    apply Circle.ext
    change ‖(wind b z : ℂ)‖⁻¹ • (wind b z : ℂ) = (wind b z : ℂ)
    simp
  change wind b (unit (normal b z)) = z
  rw [h,twice]

private def segment (t : I) (x : X) : E :=
  ((t : ℝ) • x.val.1, ((1 - (t : ℝ)) + (t : ℝ) * ‖x.val.2‖) • (unit x : ℂ))

private theorem inside (t : I) (x : X) : segment t x ∈ complement standard := by
  have h : 0 < (1 - (t : ℝ)) + (t : ℝ) * ‖x.val.2‖ := by
    rcases t.property.2.eq_or_lt with he|ht
    · rw [he]; simpa using nz x
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg t.property.1 (nz x).le)
  have h₁ := x.property.1
  change Complex.normSq x.val.1 + Complex.normSq x.val.2 ≤ 1 at h₁
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h₁
  refine ⟨?_,?_⟩
  · change Complex.normSq ((t : ℝ) • x.val.1) +
      Complex.normSq (((1 - (t : ℝ)) + (t : ℝ) * ‖x.val.2‖) • (unit x : ℂ)) ≤ 1
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,norm_smul,norm_smul,
      Circle.norm_coe,Real.norm_of_nonneg h.le,Real.norm_of_nonneg t.property.1,mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (t : ℝ)),
      mul_nonneg (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))
        (show 0 ≤ 1 - ‖x.val.2‖ by nlinarith [sq_nonneg ‖x.val.1‖])]
  · rintro ⟨_,_,he⟩
    exact smul_ne_zero h.ne' (Circle.coe_ne_zero (unit x)) (congrArg Prod.snd he).symm

private def hom (b : Bool) : ((normal b).comp (back b)).Homotopy (ContinuousMap.id X) where
  toFun z := ⟨segment z.1 z.2,inside z.1 z.2⟩
  continuous_toFun := by
    have hn (x : I × X) := (nz x.2).ne'
    unfold segment
    fun_prop (disch := exact hn)
  map_zero_left x := by
    apply Subtype.ext
    change segment 0 x = (0, (wind b (wind b (unit x)) : ℂ))
    simp [segment,twice]
  map_one_left x := by
    apply Subtype.ext
    change segment 1 x = x.val
    have hu : (unit x : ℂ) = ‖x.val.2‖⁻¹ • x.val.2 := rfl
    simp only [segment,show ((1 : I) : ℝ) = 1 from rfl,one_smul,sub_self,zero_add,one_mul,hu,
      smul_smul,mul_inv_cancel₀ (nz x).ne']

theorem deform : Deform_Stmt := by
  intro b
  refine ⟨back b,recovers b,hom b,?_⟩
  intro t z
  apply Subtype.ext
  change segment t (normal b z) = (0,(wind b z : ℂ))
  have he : (unit (normal b z) : ℂ) = ‖(wind b z : ℂ)‖⁻¹ • (wind b z : ℂ) := rfl
  change ((t : ℝ) • (0 : ℂ), ((1-(t : ℝ)) + (t : ℝ) * ‖(wind b z : ℂ)‖) •
    (unit (normal b z) : ℂ)) = _
  simp [he]

theorem base : Base_Stmt := by
  have c : Compress X := by
    let H := (hom false).symm
    refine ⟨H.toContinuousMap,H.apply_zero,range (normal false),isCompact_range
      (normal false).continuous,?_⟩
    intro x
    exact ⟨back false x,(H.apply_one x).symm⟩
  have rim' (b : Bool) (z : Circle) : normal b z ∈ rim standard := by
    change Complex.normSq 0 + Complex.normSq (wind b z : ℂ) = 1
    simp [Complex.normSq_eq_norm_sq]
  exact ⟨c,RudolphCompact.disk _ _ RudolphSmooth.Controls.flat c,fun b =>
    ⟨rim' b 1,fun t => rim' b (turn t)⟩⟩

end
end Frontier.RudolphFlat
