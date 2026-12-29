module

public import Frontier.RudolphSurface6MWeight.Statements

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
namespace Frontier.RudolphSurface6MWeight

open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select
open Frontier.RudolphSurface6KPath Frontier.RudolphSurface6JActual
  Frontier.RudolphSurface6DTable Frontier.RudolphSurface6GFrame
  Frontier.RudolphSurface6FMark Frontier.RudolphHandles5Order Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Tests
open Frontier.RudolphSurface6LGraph Frontier.RudolphSurface6EScan Frontier.RudolphSurface6CPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphPageH1 Frontier.RudolphHandlePeriods
  Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Detect Frontier.RudolphHandles5Patch
  Frontier.RudolphLagFinish Frontier.RudolphXPage Frontier.RudolphHandles5Region
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}



theorem combine : Combine_Stmt := by
  intro N W B Y k _ _ T U S num nz supp y r
  choose z hz using fun e => RudolphSurface6FMark.probe num nz supp e
  choose u hu using fun e => periods y (z e)
  let F : Travel y →+ k := AddMonoidHom.mk'
    (fun g => ∑ e, (r e:k) * u e g)
    (by intro a b; simp only [map_add,mul_add,Finset.sum_add_distrib])
  refine ⟨∑ e, (r e:k) • z e,F,?_,?_⟩
  · intro l
    change ∑ e, (r e:k) * u e (cls l) = _
    rw [Submodule.coe_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu i,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
  rintro g n ⟨w,hw,rfl⟩
  change ∑ e, (r e:k) * u e g = _
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,hz i (hw i) _ (hu i)]

theorem initial : Initial_Stmt := by
  rintro X _ A D Z h x R _ n m p _ K idx pos G v ζ rev U sites J V y a f g L sel sec rd
    good ⟨r,s,ink,cr,hs⟩ edges cap
  have num := G.label.numeric G.D.block
  have sk : (G.S : GaloisField p 2) ≠ 0 := by
    intro h
    apply sel.2.2.2.1
    rwa [ZMod.natCast_eq_zero_iff,← CharP.cast_eq_zero_iff (GaloisField p 2) p]
  have sup := support num sec
  obtain ⟨z,u,hu,hz⟩ := combine num sk sup y r
  obtain ⟨w,v',hv,hw⟩ := combine num sk sup y s
  have follow (i c) : Follows u v' ink (L i c) := by
    intro d hd
    obtain ⟨d₁,d₂,axis⟩ := hs i c d hd
    exact ⟨hz _ _ d₁,hw _ _ d₂,axis⟩
  obtain ⟨m,b,c,node,q,own,bg,att,sees,wd⟩ :=
    RudolphSurface6DTable.assemble good hu hv (crossing cr follow)
  obtain ⟨d,hd⟩ := rd.2 g
  let P : Handles G.D (Slice Z A h) := ⟨y,m,b,c,node⟩
  refine ⟨P,⟨fun _ => inner,d,q,own,bg,?_⟩,att,sees⟩
  have eq : (fun i c => -cls (RudolphBookLoops.based (V i) inner c (d i c))) =
      outline G.D a f g := funext fun i => funext (hd i)
  dsimp only
  rw [eq]
  refine ⟨?_,cap⟩
  intro i
  rcases edges i with ⟨tip,te⟩|⟨j,rj,cj,pj,holes,bj,tj⟩
  · exact Or.inl ⟨tip,fun e => (wd i e).trans (te e)⟩
  refine Or.inr ⟨j,rj,cj,pj,holes,bj,fun e => ?_⟩
  exact eq_sub_iff_add_eq.mp ((wd i e).trans (tj e))

end Frontier.RudolphSurface6MWeight
end

