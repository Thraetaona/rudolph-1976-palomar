module

public import Frontier.RudolphDual4Cover.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Cover
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphPageH1
  Frontier.RudolphPageDual Frontier.RudolphHeightBoundary Frontier.RudolphCoverRank
  Frontier.RudolphDual4Tails Frontier.RudolphDual4Rank Frontier.RudolphDual4Cap
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {ρ : Travel x →+ G} {W : FiberBundleCore X X G}


theorem group (reg : Regular ρ W) (K : Set X) (u : G) : Shifts (turns reg K u) := by
  constructor
  · rintro ⟨⟨y,v⟩,h⟩
    apply Subtype.ext
    change G at v
    change (⟨y, (0:ℤ) • u + v⟩ : W.TotalSpace) = _
    rw [zero_zsmul,zero_add]
  rintro n m ⟨⟨y,v⟩,h⟩
  apply Subtype.ext
  change G at v
  change (⟨y,n • u + (m • u + v)⟩ : W.TotalSpace) = ⟨y,(n+m) • u + v⟩
  rw [add_zsmul,add_assoc]

theorem cover : Cover_Stmt := by
  intro k X G _ _ _ _ K A x ρ W l h u le reg deg hh pair loc
  obtain ⟨L,cap⟩ := loc
  have height : Level (turns reg K u) (fun y => h y.val) := by
    intro n y
    change h (deck W (n • u) y.val) = _
    rw [hh.1.2.1,map_zsmul,deg,smul_eq_mul,mul_one]
  let S := inside W.proj K A
  let i : C(↥(W.proj ⁻¹' A),↥S) := ⟨fun v => ⟨sub W.proj le v,v.property⟩,by fun_prop⟩
  let j : C(↥S,↥(W.proj ⁻¹' A)) := ⟨fun v => ⟨v.val.val,v.property⟩,by fun_prop⟩
  let e : H1 k ↥S ≃ₗ[k] H1 k ↥(W.proj ⁻¹' A) :=
    { toLinearMap := pull k i
      invFun := pull k j
      left_inv := by
        intro a
        obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
        rfl
      right_inv := by
        intro a
        obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
        rfl }
  let _ : Module.Finite k (H1 k ↥(W.proj ⁻¹' A)) := pair.2.2.1
  have fin : Module.Finite k (H1 k ↥S) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have bd := RudolphDual4Cap.rank (group reg K u) height pair.2.1 fin cap
  let r := pull k (RudolphSmall.incl S)
  have eq : LinearMap.range (pull k (sub W.proj le)) = (LinearMap.range r).map e.toLinearMap := by
    have a : pull k (sub W.proj le) = e.toLinearMap.comp r := by
      apply LinearMap.ext
      intro b
      obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rfl
    rw [a,LinearMap.range_comp]
  unfold Enough
  rw [eq,← e.finrank_eq,← (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq]
  exact bd

end
end Frontier.RudolphDual4Cover
