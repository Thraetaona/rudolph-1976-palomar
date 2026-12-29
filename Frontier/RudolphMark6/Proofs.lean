module

public import Frontier.RudolphMark6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphMark6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
open Frontier.RudolphList6 Frontier.RudolphXHodge

theorem mark : Mark_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A D I R B
  refine ⟨⟨fun b => (R.row b.1).point b.2,fun b => R.period b.1 b.2,?_,?_,?_⟩⟩
  · rintro ⟨u,j⟩ ⟨z,k⟩ t h
    change D.w^[t] ((R.row u).point j) = (R.row z).point k at h
    have same (t : ℕ) : Joined (I.root u) (D.w^[t] ((R.row u).point j)) := by
      induction t with
      | zero => exact (R.row u).same j
      | succ t ih =>
        rw [iterate_succ_apply']
        exact (I.fixed u).trans (ih.map D.w.continuous)
    have join := same t
    rw [h] at join
    obtain rfl := I.separate u z (join.trans ((R.row z).same k).symm)
    have e : j = k := (R.row u).distinct _ _ _ h
    rw [e]
  · rintro x inv ⟨t,ht,y,hy,move⟩
    have bad : ¬ RegularAt D.w x := fun h => move (h t ht y hy)
    obtain ⟨u,hu⟩ := I.full x ⟨inv,bad⟩
    obtain ⟨j,k,hk⟩ := (R.row u).covers x hu bad
    exact ⟨⟨u,j⟩,k,hk⟩
  · exact fun b k h => R.discs b.1 b.2 k h

theorem transport : Transport_Stmt := by
  intro V H _ _ _ _ ω U T m C q act R
  refine ⟨⟨R.m,q.toLinearMap.comp R.X,q.toLinearMap.comp R.Y,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [← q.finrank_eq]
    exact R.size
  · intro v hv
    simpa only [LinearMap.BilinForm.congr_apply,LinearEquiv.symm_symm,
      LinearMap.comp_apply,LinearEquiv.coe_coe] using R.positive v hv
  · intro a
    simp only [LinearMap.comp_apply,R.left]
  · intro a
    simp only [LinearMap.comp_apply,R.right,map_neg]
  · intro a
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,← act,R.realPart,map_sub,map_smul]
  · intro a
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,← act,R.imagPart,map_add,map_smul]
  · intro i
    obtain ⟨v,z,hx,hy⟩ := R.off i
    refine ⟨v,z,?_,?_⟩
    · simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,act,map_sum,map_smul] using congrArg q hx
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,act,map_sum,map_smul,map_neg] using congrArg q hy

theorem action : Action_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A D V _ _ _ ω U J skew comp per
  obtain ⟨I,R,B,⟨test⟩⟩ := per
  exact ⟨I.m,charts R B,mark R B,RudolphTest6.action comp skew test⟩

end Frontier.RudolphMark6
end
