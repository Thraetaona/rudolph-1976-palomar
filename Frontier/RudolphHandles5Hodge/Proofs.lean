module

public import Frontier.RudolphHandles5Hodge.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1700000

noncomputable section
namespace Frontier.RudolphHandles5Hodge
open Frontier.RudolphXHodge
open scoped Classical
variable {H : Type} [AddCommGroup H] [Module ℝ H]
  {ω : LinearMap.BilinForm ℝ H} {U : Module.End ℝ H} {L : Submodule ℝ H}

open Frontier.RudolphHandles5Metric

theorem plane : Plane_Stmt := by
  intro H _ _ _ ω U L s K nd skew lag p
  have iso (y z : L) : ω y.val z.val = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.mp (show z.val ∈ ω.orthogonal L by
      rw [lag];exact z.property) _ y.property
  let q := L.subtype.coprod K
  have inj : Function.Injective q := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ h
    change x.val + K y = 0 at h
    have ey : y = 0 := by
      by_contra n
      have k := p.pos y n
      rw [eq_neg_of_add_eq_zero_right h,map_neg,LinearMap.neg_apply,iso,neg_zero] at k
      exact lt_irrefl _ k
    rw [ey,map_zero,add_zero] at h
    exact Prod.ext (Subtype.ext h) ey
  have dim : Module.finrank ℝ (L × L) = Module.finrank ℝ H := by
    have e := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := ω) L
    rw [lag,LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot.mp nd,
      inf_bot_eq,finrank_bot,add_zero] at e
    rw [Module.finrank_prod,e]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := q)).mp inj
  let E := LinearEquiv.ofBijective q ⟨inj,sur⟩
  have showE (x y : L) : E (x,y) = x.val + K y := rfl
  refine ⟨E,?_,?_,?_⟩
  · intro x
    rw [showE,map_zero,add_zero]
  · intro x y ne
    rw [showE,showE,map_neg,map_add ω,LinearMap.add_apply,map_add,map_add,
      iso,map_neg,map_neg,p.iso,skew x.val (K x),neg_neg,zero_add,neg_zero,add_zero]
    have nonneg (t : L) : 0 ≤ ω (K t) t.val := by
      by_cases ht : t = 0
      · simp [ht]
      exact (p.pos t ht).le
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun e => ne (Prod.ext hx e)
      exact add_pos_of_nonneg_of_pos (nonneg _) (p.pos y hy)
    exact add_pos_of_pos_of_nonneg (p.pos x hx) (nonneg _)
  intro x y
  rw [showE,showE,map_add,p.commute]
  rfl

def quarter (V : Type) [AddCommGroup V] [Module ℝ V] : (V × V) ≃ₗ[ℝ] (V × V) where
  toFun p := (p.2,-p.1)
  invFun p := (-p.2,p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [add_comm]
  map_smul' r p := by simp

def reflect (V : Type) [AddCommGroup V] [Module ℝ V] : (V × V) ≃ₗ[ℝ] (V × V) where
  toFun p := (p.1,-p.2)
  invFun p := (p.1,-p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [add_comm]
  map_smul' r p := by simp

theorem hodge : Hodge_Stmt := by
  intro H _ _ _ ω U L m nd skew keep lag s hm ord
  obtain ⟨h,inv⟩ := average hm ord
  obtain ⟨K,p⟩ := partner nd skew keep lag s inv
  obtain ⟨E,pl⟩ := plane nd skew lag p
  let J := E.symm.trans ((quarter L).trans E)
  let C := E.symm.trans ((reflect L).trans E)
  have j (x y : L) : J (E (x,y)) = E (y,-x) := by
    change E (quarter L (E.symm (E (x,y)))) = _
    rw [E.symm_apply_apply]
    rfl
  have c (x y : L) : C (E (x,y)) = E (x,-y) := by
    change E (reflect L (E.symm (E (x,y)))) = _
    rw [E.symm_apply_apply]
    rfl
  have cs (x y : L) : C.symm (E (x,y)) = E (x,-y) := by
    apply C.symm_apply_eq.mpr
    rw [c,neg_neg]
  refine ⟨J,⟨?_,?_,?_⟩,?_⟩
  · intro v
    obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective v
    rw [j,j,← map_neg]
    rfl
  · intro v nv
    obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective v
    rw [j]
    exact pl.positive x y (fun e => nv (e ▸ E.map_zero))
  · intro v
    obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective v
    rw [j,pl.diagonal,pl.diagonal,j,map_neg]
  let a := J.toLinearMap * U
  have neg : C.conj a = -a := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective v
    rw [LinearEquiv.conj_apply_apply,cs,LinearMap.neg_apply]
    change C (J (U (E (x,-y)))) = -J (U (E (x,y)))
    rw [pl.diagonal,pl.diagonal,j,j,c,map_neg,← map_neg E]
    rfl
  have eq := LinearMap.trace_conj' a C
  rw [neg,map_neg] at eq
  change LinearMap.trace ℝ H a = 0
  linarith

end Frontier.RudolphHandles5Hodge
end
