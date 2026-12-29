module

public import Frontier.RudolphSurface6FMark.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6FMark

open Frontier.RudolphZRoots Frontier.RudolphPhase Frontier.RudolphSurface6AWord Frontier.RudolphSurface6BArea
  Frontier.RudolphHandleCups Frontier.RudolphPageH1 Frontier.RudolphSurface6CPaths
  Frontier.RudolphHandlePeriods Frontier.RudolphTowers Frontier.RudolphSurface6DTable
  Frontier.RudolphSurface6EScan Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Tests
  Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Region Frontier.RudolphHandles5Turn
  Frontier.RudolphWinding Frontier.RudolphXPage Frontier.RudolphCircle FreeAddCommGroup
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandles5Rank
variable {N S : ℕ} {D : Forest N} {Y k : Type} [TopologicalSpace Y] [Field k]
  {x : Y} {f : C(Y,Y)} {U : Family D f} {A : Fin N → Set Y}

theorem probe : Probe_Stmt := by
  intro N S D Y k _ _ f U A num nz supp e
  obtain ⟨F,off,di⟩ := supp e
  obtain ⟨l,m,h⟩ := RudolphHandles5Turn.turn F
  obtain ⟨z,hz⟩ := h k inferInstance
  have ne : (D.p e.1:k) ≠ 0 := by
    obtain ⟨w,hw⟩ := num.divides e.1
    intro h
    apply nz
    rw [hw,period,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,h,zero_mul,mul_zero,zero_mul]
  have quiet : generated (Others U A e) ≤ (turnRead F).ker := by
    refine sup_le ((AddSubgroup.closure_le _).mpr ?_) ?_
    · rintro _ (⟨t,ht,rfl⟩ | ⟨p,rfl,hp⟩)
      · exact AddMonoidHom.mem_ker.mpr ((di t).trans (ite_eq_right ht))
      apply AddMonoidHom.mem_ker.mpr
      rw [turn_arc _ _ (ContinuousMap.const I 0)
        (fun s => (off _ (hp s)).trans cis_zero.symm)]
      simp
    rintro _ ⟨w,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [turnRead,AddMonoidHom.comp_apply,← natural₂,RudolphMeridianLog.cycles]
  refine ⟨(D.p e.1:k)⁻¹ • z,?_⟩
  rintro x g a ⟨p,rfl,hp⟩ u hu
  have cl : boundary1 (of p.toContinuousMap) = 0 := by
    rw [boundary1,lift_apply_of]
    change of (p 1) - of (p 0) = 0
    rw [Path.target,Path.source,sub_self]
  have eq := AddMonoidHom.mem_ker.mp (quiet hp)
  rw [map_sub,map_zsmul,sub_eq_zero,m _ cl,di,ite_eq_left rfl,zsmul_eq_mul,
    ← mul_assoc (a:ℝ) (D.p e.1:ℝ)] at eq
  have ev : l (of p.toContinuousMap) = a * (D.p e.1 : ℤ) := by
    exact_mod_cast mul_right_cancel₀ (by positivity : (2:ℝ)*Real.pi ≠ 0) eq
  have zz := hz (of p.toContinuousMap)
  rw [lift_apply_of,ev,Int.cast_mul,Int.cast_natCast] at zz
  rw [hu,Submodule.coe_smul,Pi.smul_apply,zz,smul_eq_mul,mul_left_comm,inv_mul_cancel₀ ne,mul_one]

theorem find : Find_Stmt := by
  rintro N S D Y k _ _ _ x f U A L num nz sec ⟨e,r,m,hc,hm⟩
  have s := support num sec
  obtain ⟨z,hz⟩ := probe num nz s e
  obtain ⟨w,hw⟩ := probe num nz s r
  obtain ⟨u,hu⟩ := periods x z
  obtain ⟨v,hv⟩ := periods x w
  refine ⟨z,w,u,v,hu,hv,crossing hc ?_⟩
  intro i c d hd
  obtain ⟨a,b,axis⟩ := hm i c d hd
  exact ⟨hz a u hu,hw b v hv,axis⟩

end Frontier.RudolphSurface6FMark
end

