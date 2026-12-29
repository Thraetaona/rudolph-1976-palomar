module

public import Frontier.RudolphSurface7JPropagate.Statements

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
namespace Frontier.RudolphSurface7JPropagate
open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Rim
  Frontier.RudolphHandle4Radial Frontier.RudolphCircle
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe
  Frontier.RudolphHandles5Layer Frontier.RudolphHandles5Rank Frontier.RudolphSurface7AGrid
  Frontier.RudolphSurface7BTree Frontier.RudolphSurface7CTour Frontier.RudolphSurface7DCollect
  Frontier.RudolphSurface7EInk
open Frontier.RudolphSurface7FProbe Frontier.RudolphSurface6CPaths 
  Frontier.RudolphPageH1 Frontier.RudolphHandles5Turn FreeAddCommGroup
open Frontier.RudolphSurface7GSignal Frontier.RudolphSurface6DTable Frontier.RudolphSurface6AWord
  Frontier.RudolphSurface6EScan Frontier.RudolphZRoots
open Frontier.RudolphSurface7HPanel Frontier.RudolphHandles5Order
  Frontier.RudolphSeamPaths Frontier.RudolphSurface6GFrame Frontier.RudolphHandlePeriods
  Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Detect Frontier.RudolphHandles5Patch
open Frontier.RudolphSurface7IWall
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


theorem parent {i j r : Fin N} {S : ℕ} (h : Numeric B S)
    (a : Child B i j) (b : Child B r j) : i = r := by
  have ir := b.2.2.2 i ⟨a.1,a.2.1.le⟩ (fun e => a.2.1.ne (congrArg B.copies e))
  have ri := a.2.2.2 r ⟨b.1,b.2.1.le⟩ (fun e => b.2.1.ne (congrArg B.copies e))
  exact h.unique i r ri.1 (le_antisymm ir.2 ri.2)

theorem successor {i j r : Fin N} {S : ℕ} (h : Numeric B S)
    (a : Child B i j) (b : Child B i r) : j = r :=
  h.unique j r (a.1.trans b.1.symm) (a.2.2.1.trans b.2.2.1.symm)

theorem propagate : Propagate_Stmt := by
  intro N S B num T w law step
  let trans (i j : Fin N) (h : Child B i j) (x : T i) := (step i j h x).choose
  let wf := (measure B.copies).wf
  let F (j : Fin N) (v : ∀ i : Fin N, B.copies i < B.copies j → T i) : T j :=
    if h : ∃ i, Child B i j then trans h.choose j h.choose_spec (v h.choose h.choose_spec.2.1)
    else w j
  let g := wf.fix (C := T) F
  have recEq (j : Fin N) : g j = F j (fun i _ => g i) := WellFounded.fix_eq wf F j
  refine ⟨g,?_,?_⟩
  · intro j hj
    have no : ¬ ∃ i, Child B i j := by
      rintro ⟨i,ci⟩
      have h := (num.top j).1
      rw [hj] at h
      have := ci.2.1
      have := num.level i
      omega
    rw [recEq];unfold F;rw [dite_eq_right no]
  intro i j h
  have yes : ∃ t, Child B t j := ⟨i,h⟩
  rw [recEq j];unfold F;rw [dite_eq_left yes]
  have e := parent num h yes.choose_spec
  subst i
  exact (step _ _ yes.choose_spec _).choose_spec

theorem rasterFacts : Raster_Stmt := by
  intro n p m L pe e
  let r : {b // b ∈ L} → Fin p := fun b => ⟨b.val,List.mem_range.mp (pe.mem_iff.mp b.property)⟩
  have nd : (raster p L pe).Nodup := List.Nodup.map
    (show Function.Injective r from fun _ _ h => Subtype.ext (congrArg Fin.val h))
    (List.nodup_range.perm pe.symm).attach
  have all (b : Fin p) : b ∈ raster p L pe := by
    let b' : {b // b ∈ L} := ⟨b.val, pe.mem_iff.mpr (List.mem_range.mpr b.isLt)⟩
    exact List.mem_map.mpr ⟨b',List.mem_attach _ _,rfl⟩
  constructor
  · intro d
    obtain ⟨⟨a,u⟩,rfl⟩ := e.surjective d
    rw [Finset.sum_eq_single a]
    · apply List.count_eq_one_of_mem
      · exact nd.map fun _ _ h => (Prod.mk.inj (e.injective h)).2
      exact List.mem_map.mpr ⟨u,all u,rfl⟩
    · intro b _ ne
      apply List.count_eq_zero.mpr
      intro h
      obtain ⟨_,_,eq⟩ := List.mem_map.mp h
      exact ne (Prod.mk.inj (e.injective eq)).1
    · simp
  intro α F c f hf
  rw [List.map_map,raster,List.map_map,← List.attach_map_val (l := L) (f := f)]
  exact List.map_congr_left fun b _ => hf (r b)

end Frontier.RudolphSurface7JPropagate
end

