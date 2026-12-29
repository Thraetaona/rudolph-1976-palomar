module

public import Frontier.RudolphWeight8.Statements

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
namespace Frontier.RudolphWeight8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphTrace8A Frontier.RudolphTrace8B Frontier.RudolphXHodge
  Frontier.RudolphOriented Frontier.RudolphCircle
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Frontier.RudolphStar8 Frontier.RudolphWeigh8
variable {ι : Type} [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}

open Frontier.RudolphTile8 Frontier.RudolphTrace8Permutation
open scoped Real

open Frontier.RudolphCount8
theorem zero : Zero_Stmt := by
  intro E _ _ u
  let V := Fin 0 → ℝ
  refine ⟨V,inferInstance,inferInstance,inferInstance,0,0,0,LinearEquiv.refl ℝ V,
    fun y => ⟨0,Subsingleton.elim ..⟩,?_,?_,fun x y => rfl,fun x => Subsingleton.elim ..,?_⟩
  · exact ⟨fun _ _ => Subsingleton.elim ..,fun _ _ => Subsingleton.elim ..⟩
  · exact ⟨fun _ => Subsingleton.elim ..,fun _ ne => (ne (Subsingleton.elim ..)).elim,
      fun _ => Subsingleton.elim ..⟩
  simp [signed]

theorem weighted : Extend_Stmt := by
  rintro X ι _ _ A B u p n d w ⟨a,b,c,e,f,m,k,_,hk,s,h⟩
  refine ⟨a,b,c,e,f,m,k,hk,?_⟩
  intro z r
  have l : cup z r (m • d - k • cycle p n) = 0 := by
    rw [h]
    exact DFunLike.congr_fun (RudolphOriented.chain z r) s
  rwa [map_sub,map_zsmul,map_zsmul,sub_eq_zero] at l

theorem weight : Weight_Stmt := by
  rintro X ι _ _ A B u p n d w ω rd zero' ⟨a,b,c,e,f,m,k,hk,h⟩
  let r := (m:ℝ)/k
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have r₀ : Reads (r • ω) (pull ℝ w) 0 := by
    by_cases hr : r = 0
    · rw [hr,zero_smul]
      exact zero _
    exact scale zero' r hr
  have rd' : reads (cycle p n) (r • ω) := by
    intro z v
    change (m:ℝ)/k * ω (Submodule.Quotient.mk z) (Submodule.Quotient.mk v) = _
    rw [rd]
    have l := h z v
    rw [zsmul_eq_mul,zsmul_eq_mul] at l
    field_simp
    linarith
  exact RudolphCount8.count rd' r₀ ⟨a,b,c,e,f,1,1,one_ne_zero,one_ne_zero,0,by simp⟩

end Frontier.RudolphWeight8
end
