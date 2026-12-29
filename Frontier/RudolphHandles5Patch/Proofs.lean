module

public import Frontier.RudolphHandles5Patch.Statements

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

namespace Frontier.RudolphHandles5Patch

open Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Detect
  Frontier.RudolphHandles5Tree Frontier.RudolphHandles5Order
  Frontier.RudolphHandleCups Frontier.RudolphZHolonomy Frontier.RudolphTested
  Frontier.RudolphSeamOrbit Frontier.RudolphBookCyclic Frontier.RudolphBookAnnuli
  Frontier.RudolphBookLoops Frontier.RudolphLocal5 Frontier.RudolphLagFinish

variable {N S : ℕ} {D : Forest N} {Y : Type} [TopologicalSpace Y]
  {X : Type} [TopologicalSpace X] {A : Set X}
  {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
  {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

theorem move : Permute_Stmt := by
  rintro N D Y _ k _ P L a ⟨u,v,ne⟩ e
  refine ⟨fun t => a (e t.1,t.2),u,v,?_⟩
  let m (i : Fin P.g) := formAt P.g (P.rows k u) (P.rows k v) i
  change ∑ i, m (e i) ≠ 0
  rw [Equiv.sum_comp e m]
  exact ne

theorem patch : Patch_Stmt := by
  rintro N S D X _ A F Z h x R V P num nz ⟨u,a,p,own,bg,eq,cap⟩
  obtain ⟨parts,sp⟩ := RudolphHandles5Tree.expand num nz own eq
  obtain ⟨e,he⟩ := RudolphHandles5Order.order num sp cap
  obtain ⟨cnt,wd⟩ := reorderBlocks sp e
  refine ⟨e,?_,RudolphHandles5Tree.bound own bg,⟨u,a,_,cnt,wd⟩⟩
  rw [records,List.map_ofFn] at he
  exact he

set_option maxHeartbeats 1200000 in
theorem assemble : Assemble_Stmt := by
  intro X _ A F Z h x R _ _ _ n m p _ K idx pos G v ζ rev U L V P M sel sec caps patchwork a seen
  obtain ⟨e,rel,budget,w⟩ := patch (G.label.numeric G.D.block) G.nz patchwork
  obtain ⟨a',seen'⟩ := move a seen e
  exact ⟨permute P e,rel,w,(RudolphHandles5Attach.selected M sel sec caps).2 _ rel budget a' seen'⟩

end Frontier.RudolphHandles5Patch
end
