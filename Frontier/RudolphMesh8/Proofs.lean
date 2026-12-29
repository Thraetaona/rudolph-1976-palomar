module

public import Frontier.RudolphMesh8.Statements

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
namespace Frontier.RudolphMesh8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphTrace8A Frontier.RudolphTrace8B Frontier.RudolphXHodge
  Frontier.RudolphOriented Frontier.RudolphCircle
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Frontier.RudolphStar8 Frontier.RudolphWeigh8
variable {ι : Type} [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}

open Frontier.RudolphTile8 Frontier.RudolphTrace8Permutation
open scoped Real

open Frontier.RudolphCount8

open Frontier.RudolphWeight8 Frontier.RudolphTrace8Rims
variable {α : Type}
theorem sum : Sum_Stmt := by
  rintro ι α _ _ A B u θ ⟨Q,R,S,eq,er,es,a,b,c,e,rev,ha,hb,hc⟩ zero
  let f (t) := Real.cot (π * sense rev (θ t))
  have left : ∑ q, f (e (Sum.inl q)) = value A u := by
    rw [fixed A u a.rim a.k a.lt a.shift a.period a.full]
    exact Finset.sum_congr rfl (fun q _ => angle (ha q))
  have middle : ∑ r, f (e (Sum.inr (.inl r))) = value B u := by
    rw [fixed B u b.rim b.k b.lt b.shift b.period b.full]
    exact Finset.sum_congr rfl (fun r _ => angle (hb r))
  have right : ∑ s, f (e (Sum.inr (.inr s))) = -value (A*B) u := by
    rw [fixed _ _ c.rim c.k c.lt c.shift c.period c.full,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun s _ => (angle (hc s)).trans (RudolphCount8.reverse _))
  have all : ∑ t, f t = 0 := by
    rw [← Fintype.sum_equiv e (fun t => f (e t)) f (fun _ => rfl),Fintype.sum_sum_type,Fintype.sum_sum_type]
    rw [left,middle,right,← add_assoc,← sub_eq_add_neg,zero]
  cases rev with
  | false => simpa only [f,sense,Bool.false_eq_true,ite_false,RudolphCount8.reverse,
      Finset.sum_neg_distrib,neg_eq_zero] using all
  | true => exact all

theorem mesh : Mesh_Stmt := by
  rintro X α _ _ θ d w ω r z ⟨ι,_,A,B,u,p,n,t,l⟩
  exact sum l (weight r z t)

end Frontier.RudolphMesh8
end
