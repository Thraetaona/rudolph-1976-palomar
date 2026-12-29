module

public import Frontier.RudolphHandles5Turn.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Turn

open Frontier.RudolphHandles5Rank Frontier.RudolphHandles5Detect
variable {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
  {k : Type} [Field k] {P : Handles D Y} {B : Family D f}

theorem turn : Turn_Stmt := by
  intro Y _ F
  choose u hu using fun y => Circle.exp_surjective (F y)
  have edge (e : Edge Y) : ∃ n : ℤ, turnRead F (of e) =
      u (e 1) - u (e 0) + (n:ℝ) * (2 * Real.pi) := by
    obtain ⟨v,h⟩ := pathLift (F.comp e)
    have p (t : I) : Circle.exp (v t) = F (e t) := DFunLike.congr_fun h t
    change ∃ n : ℤ, RudolphMeridianLog.changeArg (of (F.comp e)) = _
    apply Circle.exp_eq_exp.mp
    rw [RudolphMeridianLog.delta _ v p,Circle.exp_sub,Circle.exp_sub,hu,hu,p,p]
  choose n hn using edge
  let l := lift n
  have all (c : C₁ Y) :
      turnRead F c = lift u (boundary1 c) + (l c:ℝ) * (2 * Real.pi) := by
    induction c using FreeAddCommGroup.induction_on with
    | zero => simp
    | of e => simpa only [boundary1,lift_apply_of,map_sub,l] using hn e
    | neg _ h => rw [map_neg,map_neg,map_neg,map_neg,h,Int.cast_neg];ring
    | add _ _ h e => rw [map_add,map_add,map_add,map_add,h,e,Int.cast_add];ring
  have m : Measures F l := fun c hc => by rw [all,hc,map_zero,zero_add]
  have tr (x : Tri Y) : n (e01 x) + n (e12 x) = n (e02 x) := by
    have cl : boundary1 (boundary2 (of x)) = 0 := by
      simp only [boundary2,boundary1,lift_apply_of,map_add,map_sub,e01,e12,e02,ContinuousMap.coe_mk]
      abel
    have z : turnRead F (boundary2 (of x)) = 0 := by
      rw [turnRead,AddMonoidHom.comp_apply,← natural₂,RudolphMeridianLog.cycles]
    rw [m _ cl] at z
    have v : l (boundary2 (of x)) = 0 := by
      exact_mod_cast (mul_eq_zero.mp z).resolve_right (by positivity)
    simpa only [l,boundary2,lift_apply_of,map_add,map_sub,sub_eq_zero] using v
  refine ⟨l,m,?_⟩
  intro k _
  let z : closed k Y := ⟨fun e => (n e:k),fun x => by rw [← Int.cast_add,tr]⟩
  refine ⟨z,?_⟩
  intro c
  induction c using FreeAddCommGroup.induction_on with
  | zero => simp
  | of x => rw [lift_apply_of,show l (of x) = n x from lift_apply_of _ _]
  | neg _ h => rw [map_neg,map_neg,h,Int.cast_neg]
  | add _ _ h e => rw [map_add,map_add,h,e,Int.cast_add]

theorem away : Away_Stmt := by
  intro Y _ N D P L a t i ne F off
  have lo : generated {d | ∃ e : Edge Y, d = of e ∧ ∀ s, e s ∉ L i} ≤ (turnRead F).ker := by
    refine sup_le ((AddSubgroup.closure_le _).mpr ?_) ?_
    · rintro _ ⟨e,rfl,he⟩
      apply AddMonoidHom.mem_ker.mpr
      rw [turn_arc _ _ (ContinuousMap.const I 0)
        (fun s => (off _ (he s)).trans cis_zero.symm)]
      simp
    rintro _ ⟨w,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [turnRead,AddMonoidHom.comp_apply,← natural₂,RudolphMeridianLog.cycles]
  exact AddMonoidHom.mem_ker.mp (lo (a t i ne))

end Frontier.RudolphHandles5Turn
end
