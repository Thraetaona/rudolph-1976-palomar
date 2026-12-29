module

public import Frontier.RudolphJets6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphJets6
open Frontier.RudolphEichlerDivisors Module

theorem realize : Realize_Stmt := by
  intro g m a b ha eq
  let r : Vec a →ₗ[ℂ] ℂ := LinearMap.proj ⟨0,ha⟩
  have sur : LinearMap.range r = ⊤ := LinearMap.range_eq_top.mpr
    (fun z => ⟨fun _ => z,rfl⟩)
  have dim := r.finrank_range_add_finrank_ker
  rw [sur,finrank_top,finrank_self] at dim
  let E := LinearEquiv.ofFinrankEq (R := ℂ) (Vec (m+b)) (Vec g × LinearMap.ker r) (by
    rw [finrank_prod]
    simp only [Vec,finrank_pi,Fintype.card_fin] at dim ⊢
    omega)
  let F := LinearEquiv.ofFinrankEq (R := ℂ) (Vec (m+b)) (Vec m × Vec b) (by
    simp [Vec,finrank_prod])
  let j : Vec (m+b) →ₗ[ℂ] Vec b := (LinearMap.snd _ _ _).comp F.toLinearMap
  let p : Vec (m+b) →ₗ[ℂ] Vec a :=
    (LinearMap.ker r).subtype.comp ((LinearMap.snd _ _ _).comp E.toLinearMap)
  let h : Vec g →ₗ[ℂ] Vec (m+b) := E.symm.toLinearMap.comp (LinearMap.inl _ _ _)
  let q : LinearMap.ker j →ₗ[ℂ] Vec m :=
    (LinearMap.fst _ _ _).comp (F.toLinearMap.comp (LinearMap.ker j).subtype)
  refine ⟨⟨m+b,h,p,r,j,q,?_,?_,?_,?_⟩⟩
  · intro x y he
    change E.symm (x,0) = E.symm (y,0) at he
    exact congrArg Prod.fst (E.symm.injective he)
  · rintro _ ⟨x,rfl⟩
    change (E (E.symm (x,0))).2.val = 0
    rw [E.apply_symm_apply]
    rfl
  · intro x hx
    refine ⟨E.symm (0,⟨x,hx⟩),?_⟩
    change (E (E.symm (0,⟨x,hx⟩))).2.val = x
    rw [E.apply_symm_apply]
  · intro x y he
    exact Subtype.ext (F.injective (Prod.ext he
      ((show (F x.val).2 = 0 from x.property).trans (show (F y.val).2 = 0 from y.property).symm)))

theorem empty : Empty_Stmt := by
  intro g m D
  have a := LinearMap.finrank_le_finrank_of_injective D.holInj
  have b := LinearMap.finrank_le_finrank_of_injective D.pullInj
  have c := D.jet.finrank_range_add_finrank_ker
  have d := (LinearMap.range D.jet).finrank_le
  simp only [Vec,finrank_pi,Fintype.card_fin] at a b c d
  omega

end Frontier.RudolphJets6
end
