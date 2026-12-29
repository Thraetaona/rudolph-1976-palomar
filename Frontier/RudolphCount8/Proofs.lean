module

public import Frontier.RudolphCount8.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphCount8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphTrace8A Frontier.RudolphTrace8B Frontier.RudolphXHodge
  Frontier.RudolphOriented Frontier.RudolphCircle
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Frontier.RudolphStar8 Frontier.RudolphWeigh8
variable {ι : Type} [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}

open Frontier.RudolphTile8 Frontier.RudolphTrace8Permutation
open scoped Real
theorem count : Count_Stmt := by
  intro X ι _ _ A B u p n d w ω r z t
  obtain ⟨U,act,_,zero⟩ := tile r z t
  obtain ⟨⟨s⟩,glue,c₁,c₂,_⟩ := t
  exact zero _ (calculate A B u c₁ c₂ (Sheet p) U (area A p)
    (rows s glue) act (fun _ _ => rfl))

theorem angle : Angle_Stmt := by
  rintro x y ⟨k,rfl⟩
  rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin,
    show π * (y + k) = π*y + k*π by ring,Real.cos_add_int_mul_pi,Real.sin_add_int_mul_pi]
  exact mul_div_mul_left _ _ (by exact zpow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))

theorem reverse : Reverse_Stmt := by
  intro x
  rw [mul_neg,Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin,Real.cos_neg,Real.sin_neg,div_neg_eq_neg_div]

end Frontier.RudolphCount8
end
