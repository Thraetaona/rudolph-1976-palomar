module

public import Frontier.RudolphClassical7Group.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Triple
  Frontier.RudolphClassical7Double Frontier.RudolphClassical6Shell
  Frontier.RudolphAmbientOriented
open scoped Classical
open Frontier.RudolphClassical7Monoid Frontier.RudolphClassical7Null Frontier.RudolphClassical7Stable
open Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types
namespace Frontier.RudolphClassical7Group

theorem same {x y} : q x = q y ↔ Stable x y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem onto (x : G) : ∃ a, q a = x := ⟨x.out,x.out_eq⟩

theorem merged (x y) : q x + q y = q (x+y) := rfl
theorem negated (x) : -q x = q (back x) := rfl

instance : AddCommGroup G where
  add_assoc := by
    intro x y z
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    obtain ⟨z,rfl⟩ := onto z
    rw [merged,merged,merged,merged,add_assoc]
  add_comm := by
    intro x y
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [merged,merged,add_comm]
  add_zero := by
    intro x
    obtain ⟨x,rfl⟩ := onto x
    exact congrArg q (add_zero x)
  zero_add := by
    intro x
    obtain ⟨x,rfl⟩ := onto x
    exact congrArg q (zero_add x)
  neg_add_cancel := by
    intro x
    obtain ⟨x,rfl⟩ := onto x
    rw [negated,merged,add_comm]
    exact same.mpr (kill (inverseSum x))
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem equality : Equality_Stmt := by
  intro a b A B
  exact same.trans (word A B)

theorem values : Value_Stmt := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b A B e
    exact congrArg q ((quotient.1 A B).mpr e)
  · intro a b c s
    exact congrArg q (cls_add (actual s)).symm
  · intro a A
    exact congrArg q (reflect A)
  · intro a A h
    exact same.mpr (kill ((equiv A).mpr h))
  intro x
  obtain ⟨y,rfl⟩ := onto x
  exact ⟨rep y,regular _,congrArg q (onRep _)⟩

theorem kernel : Kernel_Stmt := by
  unfold Kernel_Stmt
  rw [show Delete ↔ ∀ x, Stable x 0 → Slice x from detect.2]
  constructor
  · intro d a A h
    exact (equiv A).mp (d _ (same.mp h))
  intro d x h
  exact d _ (regular x) ((congrArg q (onRep x)).trans (same.mpr h))

end Frontier.RudolphClassical7Group
end

