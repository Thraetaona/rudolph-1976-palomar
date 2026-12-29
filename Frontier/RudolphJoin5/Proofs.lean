module

public import Frontier.RudolphJoin5.Statements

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

namespace Frontier.RudolphJoin5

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
open Frontier.RudolphHandles5Layer

open Frontier.RudolphHandles5Place Frontier.RudolphBookCyclic

set_option maxHeartbeats 1200000 in
theorem join : Join_Stmt := by
  intro u m K idx pos G X _ _ A D Z h x J hj R V H
  have disj := (RudolphCaps5Cuts.disjoint H).1
  obtain ⟨_,sites⟩ := H
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  let bits (i : Fin G.N) := {y | (J y).val ∈ range (V i).family.place}
  have all (i : Fin G.N) :
      ∃ (B : Bridge (forward R) (G.D.copies i) (G.D.p i) (G.D.q i))
        (r : C(Circle,Slice Z A h)), Located (D := D) B ∧ Companion (D := D) B r ∧
        Function.Injective r ∧ Null r ∧ (∃ w, boundary2 w = strip B) ∧ Local B (bits i) := by
    obtain ⟨⟨C,pat,inc⟩,cl,_,_⟩ := sites i
    have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
    obtain ⟨B,r,loc,comp,inj,nl,bnd,zz,ι,eq,hι,op,tr,inside,sep⟩ :=
      localPlace (num.level i) (num.size i).1 (hp.trans (num.size i).2) pat inc cl J hj R
    exact ⟨B,r,loc,comp,inj,nl,bnd,zz,ι,eq,hι,op,tr,inside,sep⟩
  choose U r info using all
  have lc (i) : Local (U i) (bits i) := (info i).2.2.2.2.2
  have pl : Placed U := by
    intro i a
    obtain ⟨z,ι,hz,iι,op,tr,inset,sep⟩ := lc i
    refine ⟨z,ι a,hz,iι _,op _,tr _,?_⟩
    rintro j d ne b c t ⟨y,hy⟩
    have point : arcAt (U j) d b c t ∈ bits j := by
      obtain ⟨_,ι',_,_,_,track',incl,_⟩ := lc j
      obtain ⟨v,_,ev⟩ := track' d b c t
      rw [← ev]
      exact incl _ _
    rw [← hy] at point
    have ji : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (disj i j h) (inset a y) point
    subst j
    obtain ⟨v,_,ev⟩ := tr d b c t
    exact ne (by rw [sep a d y v (hy.trans ev.symm)])
  let _ := J.symm.t2Space
  refine ⟨U,r,?_,lc,pl,rank num pl⟩
  intro i
  obtain ⟨a,b,c,d,e,_⟩ := info i
  exact ⟨a,b,c,d,e⟩

end Frontier.RudolphJoin5
end
