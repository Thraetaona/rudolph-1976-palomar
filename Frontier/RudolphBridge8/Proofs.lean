module

public import Frontier.RudolphBridge8.Statements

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
namespace Frontier.RudolphBridge8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphStar8 Frontier.RudolphGluing8
variable {ι : Type}

open Frontier.RudolphTiles8Lift Frontier.RudolphTiles8Pair Frontier.RudolphColour8
variable {Y : Type} [TopologicalSpace Y] {f : C(X,Y)} {h : C(Y,Δ2)} {d e : Tri Y}
  {p n : ι → Tri X} {A B : Equiv.Perm ι}

open scoped OnePoint
open Frontier.RudolphFold8 Frontier.RudolphTiles8Sphere
theorem bridge : Bridge_Stmt := by
  rintro X _ _ _ f w ⟨sur,fin,cov,fix⟩
  obtain ⟨d,e,h,fd,ed₁,ed₂,ed₃,rd,re,v₀,v₁,v₂,hp,hn⟩ := RudolphTiles8Sphere.sphere
  obtain ⟨ι,fi,A,B,u,p,n,ps,ns,both,ca,cb,ap,an⟩ :=
    RudolphTiles8Pair.pair fin cov d e rd re ed₁ ed₂ ed₃ w fix
  let t : Δ2 := ⟨(RudolphColour8.half,0),bot_le⟩
  have rt : regular t := by norm_num [regular,t,RudolphColour8.half]
  obtain ⟨x,hx⟩ := sur (d t)
  obtain ⟨i,_,_⟩ := ps.2 t rt x hx
  let _ : Nonempty ι := ⟨i⟩
  exact ⟨ι,fi,A,B,u,p,n,stars fd ps ns both,both,ca,cb,ap,an,
    d,e,h,fd,ps,ns,v₀,v₁,v₂,hp,hn⟩

theorem boundary : Cycle_Stmt := by
  intro X ι _ _ A B p n both
  rw [RudolphTile8.cycle,map_sub,map_sum,map_sum]
  simp only [boundary2,lift_apply_of,fun i => (both i).1,fun i => (both i).2.1,
    fun i => (both i).2.2,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp A.symm (fun i => of (e12 (p i))),
      Equiv.sum_comp (A*B).symm (fun i => of (e02 (p i))),sub_self]

end Frontier.RudolphBridge8
end
