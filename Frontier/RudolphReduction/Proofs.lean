module

public import Frontier.RudolphReduction.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphReduction

theorem boundary : Boundary_Stmt := by
  intro F E B R _ _ _ _ _ _ _ ω P i d h
  ext v
  constructor
  · intro hv
    rw [h.exactAt]
    apply h.separated
    intro x
    rw [← h.adjoint]
    exact hv (i x) ⟨x,rfl⟩
  · intro hv
    rw [h.exactAt,LinearMap.mem_ker] at hv
    intro y hy
    obtain ⟨x,rfl⟩ := hy
    rw [h.adjoint,hv,map_zero]

theorem cut : Cut_Stmt := by
  intro F B _ _ _ _ ω L J U nd refl lag iso isom stable inv
  have os (S T : Submodule F B) :
      ω.orthogonal (S ⊔ T) = ω.orthogonal S ⊓ ω.orthogonal T :=
    Submodule.orthogonalBilin_sup (B := ω) S T
  have oo := LinearMap.BilinForm.orthogonal_orthogonal nd refl
  have mid : ω.orthogonal (L ⊓ ω.orthogonal J) = L ⊔ J := by
    have h := os L J
    rw [lag] at h
    rw [← h, oo]
  refine ⟨le_sup_left, sup_le iso inf_le_right, ?_, ?_⟩
  · unfold reduced
    rw [os, mid, inf_comm, sup_comm L J, sup_inf_assoc_of_le L iso]
  · intro x hx
    obtain ⟨j,hj,l,hl,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    apply Submodule.add_mem_sup ((stable j).mpr hj)
    refine ⟨inv l hl.1, ?_⟩
    intro y hy
    obtain ⟨z,rfl⟩ := U.surjective y
    rw [isom]
    exact hl.2 z ((stable z).mp hy)

end Frontier.RudolphReduction
