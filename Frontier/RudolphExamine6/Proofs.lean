module

public import Frontier.RudolphExamine6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphExamine6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
open Frontier.RudolphList6 Frontier.RudolphXHodge
open Frontier.RudolphMark6 Frontier.RudolphSplit6 Frontier.RudolphCohom6Cup
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Restrict Frontier.RudolphLocal6
  Frontier.RudolphLocal5 Frontier.RudolphReduce5 Frontier.RudolphMarked5
  Frontier.RudolphModel5 Frontier.RudolphSingular Frontier.RudolphPageH1
  Frontier.RudolphStokes Frontier.RudolphOriented Frontier.RudolphPageCups
open Frontier.RudolphCircle Frontier.RudolphCohom6Radial Frontier.RudolphDual4Coordinates

theorem test : Test_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P _ _ _ y W A g calculus hs cov sc thick cy nz rep cap collar
  obtain ⟨D,b,rd,nd,iso,_,fin,ω,t,desc,n,skew,turn,ord,lag,⟨J,j,zero⟩,read⟩ :=
    calculus hs cov cy rep cap.some
  obtain ⟨C⟩ := collar D
  obtain ⟨c,mc⟩ := coordinates
  let _ := D.finite
  have cover := RudolphCohom6Collar.cover C mc thick y cy (nz c mc) b rd
  obtain ⟨e,re,act,d,hd,pair,readD⟩ :=
    RudolphCohom6Cup.cup_form D C mc thick y cy (nz c mc) b rd ω t desc
  refine ⟨D,C,b,rd,nd,cover.1,iso,fin,ω,t,e,d,desc,n,skew,turn,ord,lag,⟨J,j,zero⟩,
    re,act,hd,pair,readD,?_,?_⟩
  · intro split
    have exc := RudolphSplit6.finite D hs C.joint (RudolphSplit6.lift cov sc split)
    exact ⟨exc,roster D hs exc⟩
  rintro ⟨I,R,B,⟨tests⟩⟩
  let u := pull ℝ (⟨D.w,D.w.continuous⟩ : C(Space D.γ,_))
  have rev (x) : e.symm (u x) = t (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply,act,e.apply_symm_apply]
  have per : Periods D ω t :=
    ⟨I,R,B,RudolphMark6.transport (ω := ω) e.symm rev tests⟩
  obtain ⟨m,C',⟨mr⟩,⟨ac⟩⟩ := RudolphMark6.action skew j per
  exact (read J j).2 m C' mr ac

theorem character : Character_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A D V _ _ _ ω U J skew comp per _ _
  obtain ⟨m,C,⟨mr⟩,⟨ac⟩⟩ := RudolphMark6.action skew comp per
  obtain ⟨C',_,act,e,eq⟩ := RudolphCaps5Atlas.atlas D mr ac
  exact RudolphEichler.formula P J U ⟨m,fun j => (C' j).curve,act,e,eq⟩

end Frontier.RudolphExamine6
end
