module

public import Frontier.RudolphSurface6GFrame.Statements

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
namespace Frontier.RudolphSurface6GFrame

open Frontier.RudolphSurface6AWord Frontier.RudolphSurface6CPaths
  Frontier.RudolphSurface6DTable Frontier.RudolphSurface6FMark
  Frontier.RudolphHandlePeriods Frontier.RudolphTowers Frontier.RudolphBookGlue
  Frontier.RudolphHandle4Tests Frontier.RudolphPhase Frontier.RudolphMonodromy
  Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookAnnuli
  Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Tree Frontier.RudolphHandles5Order
  Frontier.RudolphHandles5Detect Frontier.RudolphHandles5Patch Frontier.RudolphSeamOrbit
  Frontier.RudolphZRoots Frontier.RudolphXPage Frontier.RudolphSmoothSigned
  Frontier.RudolphSmooth Frontier.RudolphLagFinish Frontier.RudolphSeamPaths
variable {N : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] {A : Set X}
  {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
  {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

theorem fromDrawing : Continue_Stmt := by
  rintro X k _ _ A F Z h x R _ N S D U sites V num nz sec ⟨y,r,a,L,g,inter,e,cap⟩
  obtain ⟨z,w,u,v,hz,hw,cost⟩ := RudolphSurface6FMark.find num nz sec inter
  obtain ⟨m,b,c,node,p,own,bg,att,sees,wd⟩ :=
    RudolphSurface6DTable.assemble g hz hw cost
  let P : Handles D (Slice Z A h) := ⟨y,m,b,c,node⟩
  refine ⟨P,⟨r,a,p,own,bg,?_,cap⟩,att,sees⟩
  intro i
  rcases e i with ⟨tip,te⟩|⟨j,rj,cj,pj,holes,bj,tj⟩
  · exact Or.inl ⟨tip,fun d => (wd i d).trans (te d)⟩
  refine Or.inr ⟨j,rj,cj,pj,holes,bj,fun d => ?_⟩
  exact eq_sub_iff_add_eq.mp ((wd i d).trans (tj d))

theorem initial : Initial_Stmt := by
  intro X _ A F Z h x R _ n m p _ K idx pos G v ζ rev U sites V sel sec drawing
  have sk : (G.S : GaloisField p 2) ≠ 0 := by
    intro h
    apply sel.2.2.2.1
    rwa [ZMod.natCast_eq_zero_iff,← CharP.cast_eq_zero_iff (GaloisField p 2) p]
  exact fromDrawing (G.label.numeric G.D.block) sk sec drawing

end Frontier.RudolphSurface6GFrame
end

