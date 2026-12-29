module

public import Frontier.RudolphAnnulus8E.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
  Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust
  Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
  Frontier.RudolphClassical7Wide Frontier.RudolphClassical7Widen
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D
namespace Frontier.RudolphAnnulus8E

theorem glue : Chain_Stmt := by
  intro k l m r s a b K L M H D
  have rp := H.1.1.range.1
  have sp := D.1.1.range.1
  have r1 := H.1.1.range.2
  have sr := mul_lt_of_lt_one_right rp D.1.1.range.2
  have q : r*s ∈ Ioo (0:ℝ) 1 := ⟨mul_pos rp sp,sr.trans r1⟩
  have outside {z : ℂ} (p : r < ‖z‖) : chain r a b =ᶠ[𝓝 z] a := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds p)] with w u
    exact ite_eq_left u
  have inside {z : ℂ} (p : ‖z‖ ≤ r) : chain r a b =ᶠ[𝓝 z] zoom r b := by
    rcases lt_or_eq_of_le p with u|u
    · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds u)] with w h
      exact ite_eq_right h.not_gt
    have c : Continuous (fun y : ℂ => r⁻¹ • y) := by fun_prop
    filter_upwards [c.continuousAt.eventually (D.2.1 _ (low rp u)),H.2.2 _ u] with w f g
    unfold chain attach
    split
    · rw [zoom,f,g,cscale l (inv_pos.mpr rp),smul_inv_smul₀ rp.ne']
    rfl
  have d {z : ℂ} (p : z ∈ annulus (r*s)) (h : ‖z‖ ≤ r) : r⁻¹ • z ∈ annulus s := by
    refine ⟨?_,down rp h⟩
    rw [normS (inv_pos.mpr rp),← div_eq_inv_mul,le_div_iff₀ rp,mul_comm]
    exact p.1
  have lowOut {z : ℂ} (p : z ∈ annulus (r*s)) (h : ‖z‖ ≤ r) : radiusSq (chain r a b z) ≤ r^2 := by
    rw [(inside h).self_of_nhds,zoom,scaleRad]
    exact mul_le_of_le_one_right (sq_nonneg _) (bd L M D.1 (d p h)).2
  have highOut {z} (p : z ∈ annulus (r*s)) (h : r < ‖z‖) : r^2 < radiusSq (chain r a b z) := by
    rw [(outside h).self_of_nhds]
    exact H.1.1.lower _ ⟨h.le,p.2⟩ h
  have R {z} (p : z ∈ annulus (r*s)) (u : ‖z‖ ≤ r) := zoomD rp.ne' D.1.1.smooth D.1.1.immersion (d p u)
  refine make q (ofLocal ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · intro z p
    rcases le_or_gt ‖z‖ r with u|u
    · filter_upwards [(R p u).1,eventually_eventually_nhds.mpr (inside u)] with w i j
      exact i.congr_of_eventuallyEq j
    filter_upwards [localD H.1.1.smooth (show z ∈ annulus r from ⟨u.le,p.2⟩),
      eventually_eventually_nhds.mpr (outside u)] with w i j
    exact i.congr_of_eventuallyEq j
  · intro x p y t g
    rcases le_or_gt ‖x‖ r with u|u <;> rcases le_or_gt ‖y‖ r with v|v
    · rw [(inside u).self_of_nhds,(inside v).self_of_nhds] at g
      exact nz (inv_ne_zero rp.ne') (D.1.1.inj (d p u) (d t v) (nz rp.ne' g))
    · exact ((highOut t v).not_ge ((congrArg radiusSq g.symm).trans_le (lowOut p u))).elim
    · exact ((highOut p u).not_ge ((congrArg radiusSq g).trans_le (lowOut t v))).elim
    rw [(outside u).self_of_nhds,(outside v).self_of_nhds] at g
    exact H.1.1.inj ⟨u.le,p.2⟩ ⟨v.le,t.2⟩ g
  · intro z p
    rcases le_or_gt ‖z‖ r with u|u
    · rw [(inside u).fderiv_eq]
      exact (R p u).2
    rw [(outside u).fderiv_eq]
    exact H.1.1.immersion z ⟨u.le,p.2⟩
  · intro z p j
    rcases le_or_gt ‖z‖ r with u|u
    · rw [(inside u).self_of_nhds,zoom,scaleRad,mul_pow]
      apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos rp)
      apply D.1.1.lower _ (d p u)
      rw [normS (inv_pos.mpr rp),← div_eq_inv_mul,lt_div_iff₀ rp,mul_comm]
      exact j
    exact lt_trans (by nlinarith [q.1]) (highOut p u)
  · intro z p j
    rcases le_or_gt ‖z‖ r with u|u
    · exact (lowOut p u).trans_lt (by nlinarith)
    rw [(outside u).self_of_nhds]
    exact H.1.1.upper _ ⟨u.le,p.2⟩ j
  · intro z h
    rw [(outside (r1.trans_eq (Eq.symm h))).self_of_nhds,H.1.2.1 h]
  intro z h
  have e : ‖(r*s) • z‖ ≤ r := by
    rw [normS q.1,show ‖z‖ = 1 from h,mul_one]; exact sr.le
  rw [(inside e).self_of_nhds,zoom,mul_smul,inv_smul_smul₀ rp.ne',D.1.2.2 _ h,mul_smul]

theorem trans : Trans_Stmt := by
  rintro k l m K L M ⟨_,_,H⟩ ⟨_,_,D⟩
  obtain ⟨_,h⟩ := both K L H
  obtain ⟨_,d⟩ := both L M D
  exact ⟨_,_,glue K L M h d⟩

theorem move : Ambient_Stmt := by
  intro k l u v K L U V h g
  have A := track K h
  have B := track L g
  exact ⟨fun D => trans U L V (trans U K L (symm K U A) D) B,
    fun D => trans K V L (trans K U V A D) (symm L V B)⟩

end Frontier.RudolphAnnulus8E
end
