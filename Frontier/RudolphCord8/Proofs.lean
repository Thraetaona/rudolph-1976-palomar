module

public import Frontier.RudolphCord8.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphCord8


open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology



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


open Frontier.RudolphHandles5Cover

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

open Frontier.RudolphTrace Frontier.RudolphCapPage Frontier.RudolphBookAnnuli
  Frontier.RudolphBookSlots Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphCaps5Actual

open Frontier.RudolphXTurn

open Frontier.RudolphCaps5Site Frontier.RudolphRings

open Frontier.RudolphCaps5Cuts

open Frontier.RudolphCaps5Band
open Complex Frontier.RudolphSurface7LBand
open Frontier.RudolphSurface7MTower Frontier.RudolphSurface7OBelt
open Frontier.RudolphCaps5Sweep

open Frontier.RudolphSurface7PSweep Frontier.RudolphSurface7NLink


open Frontier.RudolphSurface7QSigned
theorem transfer : Transfer_Stmt := by
  rintro a ρ ts U s h tr A B pres H
  let T := model a ρ ts
  obtain ⟨label,all,tag⟩ := H.2
  have moved (s) (y) (ne : ¬ Turns B s y) : ¬ Turns A s (h.symm y) := by
    intro e
    apply ne
    unfold Turns at e ⊢
    have k := pres.2 s (h.symm y)
    rwa [e,h.apply_symm_apply] at k
  let j : C(↥(outside T (1/4)),↥(outside U (1/4))) := ⟨h,h.continuous⟩
  have ii : Inc A B 1 j := by
    refine ⟨h.injective,1,?_,?_⟩
    · intro x
      rw [pow_one,one_mul]
      exact pres.1 x
    intro t x
    rw [Nat.cast_one,div_one]
    exact pres.2 t x
  refine ⟨j,⟨A,H,ii⟩,?_,label ∘ h.symm,fun s clk x _ ne => all s clk _ (mem_univ _) (moved s x ne),?_⟩
  · intro x z w e
    have nh : ‖((1/4:ℂ)*(w:ℂ))‖ = 1/4 := by rw [norm_mul,Circle.norm_coe]; norm_num
    exact (tr.1 x (z,(1/4:ℂ)*w) nh).mp e
  intro xs t ys eq
  obtain ⟨C,e,pat,inc,cl,ef,_,marks,cov⟩ := tag xs t ys eq
  have new := RudolphHandles5Socket.shift inc ii
  rw [one_mul] at new
  refine ⟨C,j.comp e,pat,new,?_,fun y => ⟨e y,ef y,rfl⟩,fun x => ⟨?_,mem_univ _⟩,?_⟩
  · intro x hx
    obtain ⟨op,av⟩ := cl x hx
    refine ⟨post e j h.isEmbedding op ?_,?_⟩
    · have hr : range j = univ := Set.range_eq_univ.mpr h.surjective
      rw [hr,interior_univ]
      exact mem_univ _
    rintro ⟨u,hu,eu⟩
    have len : ‖u.2‖ = 1/4 := le_antisymm hu (le_of_not_gt (fun lt =>
      (h (e x)).property.2 ⟨u,lt,eu⟩))
    have eq' := (tr.1 (e x) (RudolphSignedBook.flip s u) len).mpr (by
      rw [show RudolphSignedBook.flip s (RudolphSignedBook.flip s u) = u by cases s <;> simp [RudolphSignedBook.flip]]
      exact eu.symm)
    exact av ⟨RudolphSignedBook.flip s u,hu,eq'.symm⟩
  · change label (h.symm (h (e x))) = _
    rw [h.symm_apply_apply]
    exact (marks x).1
  intro s clk y _ ne lbl
  obtain ⟨x,hx⟩ := cov s clk (h.symm y) (mem_univ _) (moved s y ne) lbl
  exact ⟨x,(congrArg h hx).trans (h.apply_symm_apply y)⟩

theorem forget : Forget_Stmt := by
  rintro s a ρ ts U B ⟨h,l,_,u⟩
  exact ⟨h,l,u⟩

end Frontier.RudolphCord8
end
