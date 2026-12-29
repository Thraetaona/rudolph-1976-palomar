module

public import Frontier.RudolphTest6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphTest6
open Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Module Finset
open Frontier.RudolphXHodge
open scoped Classical
variable {H : Type} [AddCommGroup H] [Module ℝ H]

theorem project : Project_Stmt := by
  intro H V _ _ _ _ ω J U h skew X Y pos
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra ne
  change X v - J (Y v) = 0 at hv
  have p := pos v ne
  rw [sub_eq_zero.mp hv,skew] at p
  by_cases z : Y v = 0
  · simp [z] at p
  linarith [h.positive (Y v) z]

theorem action : Action_Stmt := by
  intro H _ _ _ ω J U h C ok skew R
  let Q := R.X - J.toLinearMap.comp R.Y
  have inj : Function.Injective Q := project ok skew R.X R.Y R.positive
  have sz : finrank ℝ (BasisIndex C R.m → ℝ) = finrank ℝ H := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    simpa only [finrank_pi] using R.size
  let E := LinearEquiv.ofBijective Q ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank sz).mp inj⟩
  let e := Pi.basisFun ℝ (BasisIndex C R.m)
  let b := e.map E
  have col (i) : b i = R.X (e i) - J (R.Y (e i)) := rfl
  have quarter (a) : J (b (.inl (a,false))) = b (.inl (a,true)) := by
    rw [col,col]
    unfold e
    rw [R.left,R.right,map_sub,ok.square,map_neg]
    abel
  have turn (a) : U (b (.inl (a,false))) =
      (eigen C a).re • b (.inl (a,false)) - (eigen C a).im • b (.inl (a,true)) := by
    rw [col,col]
    unfold e
    rw [R.left,R.right,map_sub,ok.equivariant,R.realPart,R.imagPart,
      map_add,map_smul,map_smul,map_neg,smul_sub,smul_sub,smul_neg]
    abel
  refine ⟨⟨R.m,b,quarter,?_,turn,?_,?_⟩⟩
  · intro a
    rw [← quarter,ok.square]
  · intro a
    rw [← quarter,ok.equivariant,turn,map_sub,map_smul,map_smul,← quarter,
      ok.square,smul_neg]
    abel
  intro i
  obtain ⟨v,z,x,y⟩ := R.off i
  refine ⟨univ.erase i,notMem_erase _ _,v,?_⟩
  have se := sum_erase_add (s := univ) (fun j => v j • b (.inr j)) (mem_univ i)
  simp only [z,zero_smul,add_zero] at se
  rw [se]
  simp only [col,smul_sub,sum_sub_distrib,map_sub,ok.equivariant,ok.square,e]
  have jy := congrArg J y
  simp only [map_neg,map_sum,map_smul] at jy
  rw [← x,← jy]
  abel

end Frontier.RudolphTest6
end
