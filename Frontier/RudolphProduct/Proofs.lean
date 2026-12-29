module

public import Frontier.RudolphProduct.Statements
public import Frontier.RudolphCircle.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphProduct
open Frontier.RudolphSingular Frontier.RudolphMeridian Frontier.RudolphCircle
open scoped unitInterval ComplexConjugate
noncomputable section

def orient (s : Bool) : C(Circle,Circle) :=
  if s then ContinuousMap.id _ else ⟨fun z => z⁻¹,by fun_prop⟩

theorem cancel (s : Bool) (z : Circle) : orient s (orient s z) = z := by
  cases s <;> simp [orient]

theorem angle_eq (s : Bool) (u : I) : (orient s (turn u) : ℂ) = angle s u := by
  cases s
  · exact Circle.coe_inv_eq_conj _
  · rfl

variable {a r : ℝ}

theorem radialNorm (a : ℝ) (ha : 0 < a) (z : Circle) : ‖(a:ℂ) * z‖ = a := by
  rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]

def radial (ha : 0 < a) (har : a < r) : C(Circle,↥(ann r)) :=
  ⟨fun z => ⟨(a:ℂ) * z, norm_pos_iff.mp ((radialNorm a ha z).symm ▸ ha),
    (radialNorm a ha z).trans_lt har⟩,by fun_prop⟩

theorem denom (w : ↥(ann r)) : (‖w.val‖ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.property.1)

def direction (r : ℝ) : C(↥(ann r),Circle) where
  toFun w := ⟨w.val / ‖w.val‖,by
    change w.val / (‖w.val‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr w.property.1)]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact Continuous.div continuous_subtype_val (by fun_prop) denom

theorem direction_radial (ha : 0 < a) (har : a < r) (z : Circle) :
    direction r (radial ha har z) = z := by
  apply Circle.ext
  change (a:ℂ) * (z:ℂ) / ↑‖(a:ℂ) * z‖ = (z:ℂ)
  rw [radialNorm _ ha,mul_comm,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]

def lengthAt (a : ℝ) (t : I) (w : ↥(ann r)) :=
  (1-t.val)*a + t.val*‖w.val‖

theorem between (ha : 0 < a) (har : a < r) (t : I) (w : ↥(ann r)) :
    0 < lengthAt a t w ∧ lengthAt a t w < r := by
  have lo := norm_pos_iff.mpr w.property.1
  have hi := w.property.2
  have t₀ := t.property.1
  have t₁ := sub_nonneg.mpr t.property.2
  unfold lengthAt
  constructor
  · rcases t₀.eq_or_lt with h|h
    · rw [← h]; simpa using ha
    exact add_pos_of_nonneg_of_pos (mul_nonneg t₁ ha.le) (mul_pos h lo)
  · rcases t₀.eq_or_lt with h|h
    · rw [← h]; simpa using har
    linarith [mul_le_mul_of_nonneg_left har.le t₁,mul_lt_mul_of_pos_left hi h]

def sweep (ha : 0 < a) (har : a < r) : C(I × ↥(ann r),↥(ann r)) where
  toFun z := radial (between ha har z.1 z.2).1 (between ha har z.1 z.2).2 (direction r z.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun z : I × ↥(ann r) =>
      (lengthAt a z.1 z.2:ℂ) * (direction r z.2 : ℂ))
    unfold lengthAt
    exact Continuous.mul (by fun_prop) ((direction r).continuous.comp continuous_snd).subtype_val

theorem sweep_start (ha : 0 < a) (har : a < r) (w : ↥(ann r)) :
    sweep ha har (0,w) = radial ha har (direction r w) := by
  apply Subtype.ext
  simp [sweep,radial,lengthAt]

theorem sweep_end (ha : 0 < a) (har : a < r) (w : ↥(ann r)) : sweep ha har (1,w) = w := by
  apply Subtype.ext
  change (lengthAt a 1 w:ℂ) * (w.val / (‖w.val‖:ℂ)) = w.val
  rw [show lengthAt a 1 w = ‖w.val‖ from by simp [lengthAt],mul_div_cancel₀ _ (denom w)]

theorem product : Product_Stmt := by
  rintro X B _ _ r p q i H b ⟨K⟩ a ha har s
  let v : C(X,↥(ann r)) := ⟨fun x => ⟨q x,H.mem x⟩,by fun_prop⟩
  let j : C(Circle,X) := ⟨fun z => i (b,radial ha har (orient s z)),by fun_prop⟩
  let k : C(X,Circle) := (orient s).comp ((direction r).comp v)
  have inv (z : Circle) : k (j z) = z := by
    have hv : v (j z) = radial ha har (orient s z) := Subtype.ext (H.snd _)
    change orient s (direction r (v (j z))) = _
    rw [hv,direction_radial,cancel]
  have hom : (j.comp k).Homotopic (ContinuousMap.id X) := by
    refine ⟨{
      toFun := fun z => i (K (z.1,p z.2),sweep ha har (z.1,v z.2))
      continuous_toFun := by fun_prop
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      rw [K.apply_zero,sweep_start]
      change i (b,radial ha har (direction r (v x))) =
        i (b,radial ha har (orient s (orient s (direction r (v x)))))
      rw [cancel]
    · intro x
      rw [K.apply_one,sweep_end]
      exact H.inv x
  refine ⟨j 1, turn.map j.continuous, transfer j k hom inv _ (fun _ => rfl),?_,?_⟩
  · exact fun u => H.fst (b,radial ha har (orient s (turn u)))
  · intro u
    rw [← angle_eq]
    exact H.snd (b,radial ha har (orient s (turn u)))

end
end Frontier.RudolphProduct
