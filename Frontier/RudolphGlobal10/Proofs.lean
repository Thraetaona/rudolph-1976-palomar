module

public import Frontier.RudolphGlobal10.Statements
public import Frontier.RudolphPartition10.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 5000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphGlobal10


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

open Frontier.RudolphSurface7QSigned Frontier.RudolphCaps5Confine

open Frontier.RudolphSurface7RSites Frontier.RudolphSurface7IWall
  Frontier.RudolphSurface7NLink
variable {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphCaps5Trim Frontier.RudolphCaps5Select Frontier.RudolphSurface7SIndex


open Frontier.RudolphSurface7TSelect Frontier.RudolphLine8 Frontier.RudolphRoot8
open Frontier.RudolphAlign10 Frontier.RudolphWide9 Frontier.RudolphTower9
open Frontier.RudolphStage10 Frontier.RudolphPattern10A Frontier.RudolphPattern10D
  Frontier.RudolphDown9

open Frontier.RudolphPattern10E Frontier.RudolphFrame10 Frontier.RudolphCluster10
open Frontier.RudolphBridge8 (Cover)
open Frontier.RudolphLabels9 (Germ)
open Frontier.RudolphCaps5Glue (disk base glued closes inject)
open Frontier.RudolphPlaced9 (Globe)
open Frontier.RudolphAction9 (Acts)
open Frontier.RudolphPartition10

theorem assemble : Map_Stmt := by
  intro X _ _ n m K idx pos A D Z h x G R ρ J V γ S r hm cl cp globe eqRoot fixed prep hj split δ w time bd acts
  let _ := J.symm.t2Space
  let _ := isCompact_iff_compactSpace.mp cp
  obtain ⟨inc,cmp,t,φ,e,F,_,_,keys,locations,_,inj,body,discs,idle,cov,germs⟩ :=
    RudolphTerminal10.actual (G := G) (V := V) hm cl cp globe eqRoot fixed bd acts
  let _ := cmp
  let _ := (RudolphHaus7.haus φ).2
  let _ := (glued φ).2.2.2
  have baseIff (x : trim V) : base δ x ∈ range e ↔ x.val ∈ S := by
    constructor
    · rintro ⟨⟨y|⟨b,z⟩⟩,eq⟩
      · have same := (closes δ).injective ((body y).symm.trans eq)
        rw [← same]
        exact y.property
      cases (discs b z).symm.trans eq
    intro m
    exact ⟨_,body ⟨_,m⟩⟩
  have rim (k z) (h : disk δ k z ∈ range e) : base δ (δ k 1) ∈ range e := by
    apply (baseIff _).mpr
    apply (locations k 1).mpr
    obtain ⟨⟨y|⟨b,u⟩⟩,eq⟩ := h
    · cases (body y).symm.trans eq
    exact ⟨b,(inject ((discs b u).symm.trans eq)).1⟩
  let head : Part δ := { X := RudolphCaps5Glue.Space φ, e := e, F := F, inj := inj, cov := cov, rim := rim }
  have pieces (l : Fin G.N) : ∃ P : Fin (G.D.copies l) → Part δ, Moves P w ∧
      (∀ c, Has (P c) ⟨l,c,false⟩) ∧
      (∀ k xs v t ys, (G.rep (idx k)).ts = xs ++ v :: t :: ys →
        Assigned G k t l → ∀ i, Assigned G k v i → ∀ b, ∃ c, Has (P c) ⟨i,b,true⟩) ∧
      ∀ c (y : trim V), Over (P c) y ↔ InSheet G ρ J V γ l c y.val := by
    obtain ⟨k,xs,t,ys,eq,a⟩ := RudolphIndex10.every G l
    obtain ⟨P,move,small,big,overP⟩ := RudolphRun10.run prep hj bd acts k xs t ys eq l a
    refine ⟨P,move,small,?_,fun c y => (overP c y).trans
      (RudolphPartition10.index (ρ := ρ) (J := J) (V := V) (γ := γ) k xs t ys eq l a c y.val).symm⟩
    intro j us v u vs eq' a' i ai
    have eq'' : (G.rep (idx j)).ts = (us ++ [v]) ++ u :: vs := by simpa using eq'
    obtain ⟨rfl,e',_,_⟩ := RudolphIndex10.unique G eq a eq'' a'
    exact big us v i e' ai
  choose P H using pieces
  let I := Option (Σ l, Fin (G.D.copies l))
  let allP : I → Part δ := fun i => i.elim head (fun z => P z.1 z.2)
  refine cluster allP w ?_ ?_ ?_
  · intro y
    have iff (i : I) : Over (allP i) y ↔ atIndex G ρ J V γ S i y.val := by
      rcases i with _|⟨l,c⟩
      · exact baseIff y
      exact (H l).2.2.2 c y
    obtain ⟨i,a,b⟩ := partition prep hj split y.val y.property
    exact ⟨i,(iff i).mpr a,fun j h => b j ((iff j).mp h)⟩
  · rintro ⟨i,b,_|_⟩
    · exact ⟨some ⟨i,b⟩,(H i).2.1 b⟩
    by_cases h : G.D.root i = i
    · obtain ⟨k,hk⟩ := (keys ⟨i,b,true⟩).mpr ⟨h,rfl⟩
      exact ⟨none,disk φ k,.one,fun z => (discs k z).trans (by rw [hk]),germs k⟩
    obtain ⟨k,xs,v,t,ys,eq,ai⟩ := RudolphIndex10.more G i h
    have eq' : (G.rep (idx k)).ts = (xs ++ [v]) ++ t :: ys := by simpa using eq
    obtain ⟨l,a,_⟩ := RudolphIndex10.find G k (xs ++ [v]) t ys eq'
    obtain ⟨c,hc⟩ := (H l).2.2.1 k xs v t ys eq a i ai b
    exact ⟨some ⟨l,c⟩,hc⟩
  rintro (_|⟨l,c⟩) u
  · exact ⟨none,u,idle u,rfl⟩
  obtain ⟨c',z,e₁,e₂⟩ := (H l).1 c u
  exact ⟨some ⟨l,c'⟩,z,e₁,e₂⟩

end Frontier.RudolphGlobal10
end
