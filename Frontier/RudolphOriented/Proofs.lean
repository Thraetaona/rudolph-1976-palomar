module

public import Frontier.RudolphOriented.Statements
public import Frontier.RudolphMeasured.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphOriented
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual
  Frontier.RudolphMonodromy Frontier.RudolphMeasured
noncomputable section
variable {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
  {u : G} {h : W.TotalSpace → ℝ} {x : X}

open FreeAddCommGroup

theorem chain (z w : closed k X) : (cup z w).comp boundary3 = 0 := by
  apply lift_ext
  intro d
  simp only [AddMonoidHom.comp_apply,boundary3,map_sub,map_add,cup,lift_apply_of,
    AddMonoidHom.zero_apply]
  change z.val (e12 (f3 d)) * w.val (e12 (f0 d)) -
      z.val (e02 (f3 d)) * w.val (e12 (f0 d)) +
      z.val (e01 (f3 d)) * w.val (e02 (f0 d)) -
      z.val (e01 (f3 d)) * w.val (e01 (f0 d)) = 0
  rw [← z.property (f3 d),← w.property (f0 d)]
  ring

theorem symplectic : Symplectic_Stmt := by
  intro k X _ _ v c p ω read
  let i : C(X,X) := ⟨v,v.continuous⟩
  let j : C(X,X) := ⟨v.symm,v.symm.continuous⟩
  have ij : (pull k i).comp (pull k j) = LinearMap.id := by
    rw [compose,show j.comp i = ContinuousMap.id X from ContinuousMap.ext v.symm_apply_apply,identity]
  have ji : (pull k j).comp (pull k i) = LinearMap.id := by
    rw [compose,show i.comp j = ContinuousMap.id X from ContinuousMap.ext v.apply_symm_apply,identity]
  refine ⟨LinearEquiv.ofLinearMap _ _ ij ji,rfl,?_⟩
  intro a b
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ b
  change ω (Submodule.Quotient.mk (pre k i z)) (Submodule.Quotient.mk (pre k i w)) = _
  have eq : cup (pre k i z) (pre k i w) = (cup z w).comp (push₂ i) := by
    apply lift_ext
    intro q
    change _ = cup z w (of (i.comp q))
    simp only [cup,lift_apply_of]
    rfl
  obtain ⟨d,ed⟩ := p
  rw [read,read,eq,AddMonoidHom.comp_apply,← sub_eq_zero,← map_sub,ed]
  exact DFunLike.congr_fun (chain z w) d

theorem oriented : Oriented_Stmt := by
  intro k X G _ _ _ _ K A F W l u h x le R tot c hc g pres H D fill inj f V
  obtain ⟨ω,read,skew,_,eval⟩ := tot.2.2.2 c hc
  obtain ⟨T,t,act⟩ := symplectic k _ _ c pres ω read
  refine ⟨ω,T,read,?_,t,act,?_,(eval D fill).2 inj⟩
  · intro a b ab
    exact (skew b a).trans ((congrArg Neg.neg ab).trans neg_zero)
  · intro v hv
    change T.toLinearMap v ∈ _
    rw [t]
    exact tot.2.1 g v hv

end
end Frontier.RudolphOriented
