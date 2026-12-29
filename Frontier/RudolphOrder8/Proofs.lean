module

public import Frontier.RudolphOrder8.Statements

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
namespace Frontier.RudolphOrder8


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
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


theorem negative {Q : Type} [AddGroup Q] {α : Type} (f : α → Q) (L : List α) :
    (L.reverse.map fun i => -f i).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons i l ih => simp only [List.reverse_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,neg_add_rev]

theorem ordered : List_Stmt := by
  intro n m K idx pos G Q _ t u zero eq
  let ind := fun k => (G.label.root k).val
  let w := fun i => (⟨0,(G.label.numeric G.D.block).level i⟩ : Fin (G.D.copies i))
  have inj : Function.Injective ind := fun _ _ e => G.label.root.injective (Subtype.ext e)
  refine ⟨(List.ofFn ind).reverse,w,?_,?_⟩
  · intro i
    rw [List.count_reverse]
    split
    next yes =>
      apply List.count_eq_one_of_mem (List.nodup_ofFn.mpr inj)
      obtain ⟨k,hk⟩ := G.label.root.surjective ⟨i,yes⟩
      exact List.mem_ofFn.mpr ⟨k,congrArg Subtype.val hk⟩
    next no =>
      apply List.count_eq_zero.mpr
      intro hi
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hi
      exact no (G.label.root k).property
  rw [List.map_reverse,List.map_ofFn,show (fun i => t i (w i)) ∘ ind = (fun i => -u i)
    from funext fun i => eq i _]
  have eg := negative u (List.ofFn (id : Fin m → Fin m))
  simpa only [List.map_reverse,List.map_ofFn,Function.comp_id,zero,neg_zero] using eg

theorem close : Close_Stmt := by
  intro X _ n m K idx pos A D Z h x G R V y a u zero facts
  let val := fun i => if hi : G.D.root i = i then u (G.label.root.symm ⟨i,hi⟩) else 0
  have result (k) : val (G.label.root k).val = u k := by
    unfold val
    rw [dite_eq_left (G.label.root k).property]
    exact congrArg u (G.label.root.symm_apply_apply _)
  have one (i c) : ∃ d : Path y (seam (V i) inner c 1), G.D.root i = i →
      cls (RudolphBookLoops.based (V i) inner c d) = val i := by
    by_cases hi : G.D.root i = i
    · obtain ⟨k,hk⟩ := G.label.root.surjective ⟨i,hi⟩
      have he : (G.label.root k).val = i := congrArg Subtype.val hk
      subst i
      let t := seam (V (G.label.root k).val) inner c
      let d := a (t 1)
      obtain ⟨g,hg⟩ := ((toValue a t d).thenFree (facts k c)).reverseFree
      obtain ⟨p,rfl⟩ := RudolphHandleCups.representative g
      refine ⟨p.trans d, fun _ => ?_⟩
      rw [RudolphBookLoops.based,RudolphSurface6LGraph.baseChange,result]
      exact hg.symm
    exact ⟨a _,fun e => (hi e).elim⟩
  choose d hd using one
  refine ⟨d,ordered G _ u zero ?_⟩
  intro k c
  exact congrArg Neg.neg ((hd _ c (G.label.root k).property).trans (result k))

end Frontier.RudolphOrder8
end
