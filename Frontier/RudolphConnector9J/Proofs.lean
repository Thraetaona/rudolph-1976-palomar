module

public import Frontier.RudolphConnector9J.Statements

@[expose] public section


set_option maxHeartbeats 1700000
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift
open Frontier.RudolphSplice5Unary Frontier.RudolphSplice5Gauge
open Frontier.RudolphCrop7
open Frontier.RudolphSlide7 Frontier.RudolphSingular Frontier.RudolphZHolonomy
  Frontier.RudolphSurface7IWall Frontier.RudolphSurface6KPath Frontier.RudolphCircle
open Frontier.RudolphDiameter7
open Frontier.RudolphBook4Angle Frontier.RudolphBook4Shear Frontier.RudolphBook4Bridge
  Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked Frontier.RudolphSplice5Refit
  Frontier.RudolphSplice5Mark Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Ring
  Frontier.RudolphSplice5Turn Frontier.RudolphRouted7
open Frontier.RudolphForest8
namespace Frontier.RudolphConnector9


open Frontier.RudolphCollar8 Frontier.RudolphDiskExterior Frontier.RudolphMeridianLog

theorem forgetLink : Recover_Stmt := by
  rintro m W e a s P _ i j ⟨l,r,U,b,roots,ordered,hom,tight,_⟩
  exact ⟨l,r,U,b,roots,ordered,hom,tight⟩

theorem layout : Layout_Stmt := by
  rintro m W k ⟨T,R,B,BT,P,top,cp,i,j,l,g,L,roots,rim,order,pic⟩ ready d e r D E
  filter_upwards [bridge D E B (RudolphForest8.forget BT),Ioo_mem_nhdsGT E.pos] with a h ha
  obtain ⟨j',q,J⟩ := h
  have hit (y : Ann) (v : Circle) (hy : j' (y,v) ∈ RudolphBookSatellite.outside T R) :
      ∃ x : P, ∀ w, j' (y,w) = j (x,w) := by
    obtain ⟨t,z⟩ := y
    obtain rfl := (J.endcap _ _ _).mp hy
    obtain ⟨x,hx⟩ := L.rim z
    exact ⟨x,fun w => (J.start z w).trans (hx w).symm⟩
  have compat : RudolphBook4Join.Compatible j j' := by
    intro x y u v h
    obtain ⟨x',eq⟩ := hit y v (by rw [← h,L.cover]; exact Or.inr (mem_range_self _))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (L.right (h.trans (eq v)))
    exact ⟨rfl,fun w => (eq w).symm⟩
  obtain ⟨S,cs,F,inj,cov,prev,old,new⟩ := fuse j j' L.right J.inj compat
  have parts : Parts W e a ↥S i F := by
    refine ⟨L.left,inj,?_,?_⟩
    · rw [J.cover,L.cover,cov,union_assoc]
    intro k x p v h
    obtain ⟨u,hu⟩ : ∃ u, ∀ w, F (p,w) = j (u,w) := by
      rcases new p with a|⟨y,hy⟩
      · exact a
      obtain ⟨x',eq⟩ := hit y v (by rw [← hy,← h,L.cover]; exact Or.inl (mem_range_self _))
      exact ⟨x',fun w => (hy w).trans (eq w)⟩
    obtain ⟨z,hz,eq⟩ := L.seam k x u v (h.trans (hu v))
    exact ⟨z,hz,fun w y h => (eq w y h).trans (hu w).symm⟩
  obtain ⟨U,hU⟩ := RudolphForest8.index (i := j') inj old
  obtain ⟨V,hV⟩ := RudolphForest8.index (i := j) inj prev
  have hj : Along e a F (fun z => U (1,z)) q := by
    intro w z
    obtain ⟨v,hv⟩ := J.along w z
    exact ⟨v,(hU _ _).trans hv⟩
  let leaves := fun k => V.comp (l k)
  have rs : Roots W i F leaves := by
    intro k z w
    obtain ⟨x,hx,eq⟩ := roots k z w
    exact ⟨x,hx,eq.trans (hV _ w).symm⟩
  obtain ⟨_,_,b,L',rs',meter⟩ := shearRoots E ha.1 ha.2 parts hj J.base.1 J.base.2 rs
  obtain ⟨s,i',j'',H,rs'',tight⟩ := markRoots E ha.1 ha.2 (RudolphZeroSurgery.slopes _ _ D _ _ E _ ha.1 ha.2)
    ready L' rs' meter
  refine ⟨ha.1,ha.2,s,S,cs,i',j'',H,leaves,V.comp g,U,b,rs'',?_,?_,tight,fusion L rim pic J inj hV hU new⟩
  · intro Y _ f y paths
    exact order (f.comp V) paths
  intro z
  have he : F (U (0,z),1) = F (V (g z),1) := by
    rw [hU,hV,J.start,rim]
  exact (Prod.mk.inj (inj he)).1

end Frontier.RudolphConnector9
end
