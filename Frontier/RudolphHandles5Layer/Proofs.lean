module

public import Frontier.RudolphHandles5Layer.Statements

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

namespace Frontier.RudolphHandles5Layer

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled
open Frontier.RudolphHandles5Cover Frontier.RudolphTrace

open Complex

theorem rotate : Rotate_Stmt := by
  intro p q hp hq v
  have norm (v : ℝ) (x : ↥(shell p q)) :
      ‖value p q (turnShell p q v x)‖ = ‖value p q x.val‖ := by
    rw [turnShell,spin_value hp hq,norm_mul,Circle.norm_coe,one_mul]
  have mem (v : ℝ) (x : ↥(shell p q)) : turnShell p q v x ∈ shell p q := by
    refine ⟨?_,show 1/4 ≤ ‖value p q (turnShell p q v x)‖ from (norm v x).symm ▸ x.property.2⟩
    change ‖(spin p q v x.val).2‖ ≤ 4
    rw [spin_norm]
    exact x.property.1
  let G (v : ℝ) (x : ↥(shell p q)) : ↥(shell p q) := ⟨_,mem v x⟩
  have cont (v : ℝ) : Continuous (G v) := by unfold G; apply Continuous.subtype_mk; unfold turnShell spin; fun_prop
  have inv (v u : ℝ) (h : v+u = 0) (x : ↥(shell p q)) : G v (G u x) = x := by
    apply Subtype.ext
    simp only [G,turnShell,spin,← mul_assoc,← Circle.coe_mul,← cis_add,← add_div,
      h,zero_div,cis_zero,Circle.coe_one,one_mul]
  let g : ↥(shell p q) ≃ₜ ↥(shell p q) :=
    ⟨⟨G v,G (-v),inv _ _ (neg_add_cancel _),inv _ _ (add_neg_cancel _)⟩,cont _,cont _⟩
  refine ⟨g,fun x => ⟨rfl,?_,?_⟩⟩
  · have nz : value p q x.val ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) x.property.2)
    change direction (value p q (spin p q v x.val)) = _
    rw [spin_value hp hq,direction_mul _ nz]
  change (‖(turnShell p q v x).2‖ ≠ 4 ∧ ‖value p q (turnShell p q v x)‖ ≠ 1/4) ↔ _
  rw [norm,turnShell,spin_norm]
  rfl

set_option maxHeartbeats 1000000 in
theorem layerMap : Layer_Stmt := by
  intro X Y _ _ _ n p q hn hp hq D C b pat e inj clear c phase J v hv
  obtain ⟨g,law⟩ := rotate hp hq v
  have act (x) : C.phase (g x) = cis v * C.phase x := by
    rw [pat.phase,pat.phase,(law x).2.1]
  have ph (x : layer p q) : C.phase (g x.val) = cis v := by
    rw [act,pat.phase,x.property,mul_one]
  have mem (x : layer p q) : D.phase (e (g x.val)) = 1 := by
    rw [phase,ph,hv,mul_inv_cancel]
  let ι : C(layer p q,Y) := ⟨fun x => J.symm ⟨e (g x.val),mem x⟩,by fun_prop⟩
  let π := fun y => (J y).val
  have cπ : Continuous π := by unfold π; fun_prop
  have iπ : Function.Injective π := fun _ _ h => J.injective (Subtype.ext h)
  have eq (x) : π (ι x) = e (g x.val) := congrArg Subtype.val (J.apply_symm_apply _)
  refine ⟨ι,?_,?_,fun x => ⟨g x.val,(law _).1,eq x,ph x⟩⟩
  · intro x y h
    exact Subtype.ext (g.injective (inj ((eq _).symm.trans ((congrArg π h).trans (eq _)))))
  intro x hx
  have core : Core (g x.val) := (law _).2.2.mpr
    ⟨fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩
  have inside : π (ι x) ∈ interior (range e) := by rw [eq]; exact (clear _ core).1
  obtain ⟨slots⟩ := RudolphBookSlots.slots n hn c
  let others := range slots.label \ {cis v}
  have cl : IsClosed others := ((Set.finite_range _).subset (show others ⊆ range slots.label
    from Set.sdiff_subset)).isClosed
  let _ : CompactSpace ↥(shell p q) := isCompact_iff_compactSpace.mp
    ((solid_compact _).inter_right (isClosed_le continuous_const (cont_value p q).norm))
  have badClosed := (((cl.preimage C.phase.continuous).isCompact).image e.continuous).isClosed
  have avoid : π (ι x) ∉ e '' (C.phase ⁻¹' others) := by
    rw [eq]
    rintro ⟨u,hu,equ⟩
    exact hu.2 ((congrArg C.phase (inj equ)).trans (ph x))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [cπ.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp inside),
    cπ.continuousAt.preimage_mem_nhds (badClosed.isOpen_compl.mem_nhds avoid)] with y hy outside
  obtain ⟨u,eu⟩ := (show π y ∈ range e from hy)
  have good : c * C.phase u ^ n = 1 := by rw [← phase,eu]; exact (J y).property
  have wanted : C.phase u = cis v := by
    by_contra ne
    exact outside ⟨u,⟨slots.onto _ good,ne⟩,eu⟩
  have val : direction (value p q (g.symm u).val) = 1 := by
    have a := act (g.symm u)
    rw [g.apply_symm_apply,wanted,pat.phase] at a
    exact mul_left_cancel (a.symm.trans (mul_one _).symm)
  refine ⟨⟨g.symm u,val⟩,iπ ?_⟩
  rw [eq]
  exact (congrArg e (g.apply_symm_apply _)).trans eu

end Frontier.RudolphHandles5Layer
end
