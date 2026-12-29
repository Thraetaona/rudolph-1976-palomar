module

public import Frontier.RudolphCarry7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
open Canon Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict Frontier.RudolphCohom6Collar
  Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Cup
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphCaps5Open
variable {X Y S B D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
namespace Frontier.RudolphCarry7

open Frontier.RudolphFour

theorem encode_map (c : Coordinates) (p : C(X,Y)) (a : C₃ X) :
    pushTwisted ℤ p 3 (encode c.three a) = encode c.three (push₃ p a) := by
  induction a using FreeAddCommGroup.induction_on with
  | zero => simp
  | neg _ h => rw [map_neg,map_neg,h,map_neg,map_neg]
  | add _ _ h j => rw [map_add,map_add,h,j,map_add,map_add]
  | of t =>
    change _ = encode c.three (of (p.comp t))
    simp only [encode,lift_apply_of,pushTwisted_single]
    rfl

theorem fill4 (c : Coordinates) (mc : Matches c) (b : C₄ X) :
    ∃ w, chainBoundary X ℤ 3 w = encode c.three (boundary4 b) := by
  induction b using FreeAddCommGroup.induction_on with
  | zero => exact ⟨0,by simp⟩
  | add _ _ h j =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := j
    exact ⟨u+v,by rw [map_add,hu,hv,map_add,map_add]⟩
  | neg _ h =>
    obtain ⟨u,hu⟩ := h
    exact ⟨-u,by rw [map_neg,hu,map_neg,map_neg]⟩
  | of t =>
    let a := of (ContinuousMap.id Δ4)
    have h : boundary3 (boundary4 a) = 0 := by
      simp only [a,boundary4,boundary3,lift_apply_of,map_add,map_sub,
        d0,d1,d2,d3,d4,f0,f1,f2,f3,ContinuousMap.coe_mk]
      abel
    let q := encode c.three (boundary4 a)
    have z : ofTwistedInt 3 q ∈ singularCycles Δ4 2 := by
      rw [singularCycles, AddMonoidHom.mem_ker, singularBoundary_ofTwistedInt]
      change ofTwistedInt 2 (chainBoundary Δ4 ℤ 2 (encode c.three (boundary4 a))) = 0
      rw [sync mc,h,map_zero,map_zero]
    let _ : ContractibleSpace Δ4 := (contractible_iff_id_nullhomotopic _).mpr
      ⟨_,⟨expandFour.symm⟩⟩
    let _ := subsingleton_reducedHomology_of_contractible (X := Δ4) (n := 3)
    let _ := (reducedHomologyEquiv Δ4 2).symm.injective.subsingleton
    obtain ⟨w,hw⟩ := (cycleClass_eq_zero_iff ⟨_,z⟩).mp (Subsingleton.elim _ _)
    have hw' : chainBoundary Δ4 ℤ 3 (scalarChain ℤ 4 w) = q := by
      rw [chainBoundary,boundary_scalarChain,hw]
      exact scalarChain_ofTwistedInt _
    refine ⟨pushTwisted ℤ t 4 (scalarChain ℤ 4 w),?_⟩
    rw [← chainBoundary_pushTwisted,hw']
    unfold q
    rw [encode_map,← natural₄]
    rfl

theorem carry : Carry_Stmt := by
  intro X _ c mc b
  obtain ⟨w,hw⟩ := fill4 c mc (prism₃ (RudolphPrism5.spin X) b)
  rw [RudolphFour.prism,sub_self,zero_sub,map_neg] at hw
  exact ⟨-w,by rw [map_neg,hw,neg_neg];rfl⟩

theorem split : Split_Stmt := by
  intro X _ U V ou ov cov y hy
  obtain ⟨a,sm,ha,b,hb⟩ := RudolphCapCycle.shrink U V ou ov cov y hy
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp sm
  refine ⟨u,v,ha,⟨b,hb⟩,?_,?_⟩
  · intro z w
    have h := DFunLike.congr_fun (RudolphOriented.chain z w) b
    rw [AddMonoidHom.comp_apply,hb,map_sub,AddMonoidHom.zero_apply,sub_eq_zero] at h
    exact h
  intro ny c mc x nx
  obtain ⟨w,hw⟩ := carry mc b
  rw [hb,sweep,map_sub,map_sub] at hw
  apply ny c mc x
  obtain ⟨t,ht⟩ := nx
  refine ⟨t-w,?_⟩
  rw [map_sub,hw]
  convert ht using 1
  unfold sweep
  abel

end Frontier.RudolphCarry7
end
