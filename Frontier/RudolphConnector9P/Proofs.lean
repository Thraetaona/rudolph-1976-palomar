module

public import Frontier.RudolphConnector9P.Statements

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

open Frontier.RudolphFilled Frontier.RudolphDiskExterior Frontier.RudolphCapPage
  Frontier.RudolphDisk8

theorem pin : Pin_Stmt := by
  intro m W d e a ρ s P _ _ i j A Q B tube ha lt L fit linked H law cap Y _ J
  let _ : T2Space Y := J.isEmbedding.t2Space
  let pr (y : Y) := (J y).val.val.val
  have ipr : Function.Injective pr := fun _ _ he => J.injective
    (Subtype.ext (Subtype.ext (Subtype.ext he)))
  obtain ⟨l,f,roots,coord,pinned⟩ := RudolphDisk8.pin L fit (forgetLink linked) H law J
  refine ⟨l,f,roots,coord,pinned,?_⟩
  obtain ⟨l',r,U,b,rs,_,_,tight,pic⟩ := linked
  have eq : l = l' := by
    funext k
    apply ContinuousMap.ext
    intro z
    obtain ⟨x,hx,ix⟩ := roots k z 1
    obtain ⟨y,hy,iy⟩ := rs k z 1
    have ex : x = y := Subtype.ext (hx.trans hy.symm)
    subst y
    exact (Prod.mk.inj (L.right (ix.symm.trans iy))).1
  subst l'
  let g : C(↥disk2,Y) := ⟨fun z => J.symm (H (Quot.mk _ (.inr z))),J.symm.continuous.comp
    (H.continuous.comp (continuous_quot_mk.comp continuous_inr))⟩
  have cf (x) : pr (f x) = j (x,1) := coord x
  have cg (z) : pr (g z) = e (z.val,(a:ℂ)) := by
    simp only [pr,g,ContinuousMap.coe_mk,J.apply_symm_apply]
    simpa [B.flow.start,cis_zero,RudolphCapPage.orient] using cap z 0
  have src (z : ↥disk2) : (z.val,(a:ℂ)) ∈ e.source := by
    apply tube.band
    exact ⟨z.property,by rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,
      Real.norm_of_nonneg ha.le]; exact lt.le⟩
  have injf : Function.Injective f := fun x y he =>
    (Prod.mk.inj (L.right ((cf x).symm.trans ((congrArg pr he).trans (cf y))))).1
  have injg : Function.Injective g := fun x y he =>
    Subtype.ext (Prod.mk.inj (e.injOn (src x) (src y)
      ((cg x).symm.trans ((congrArg pr he).trans (cg y))))).1
  have domain : Domain j e a pr = range f ∪ range g := by
    ext y
    constructor
    · rintro (⟨x,hx⟩|⟨z,hz⟩)
      · exact Or.inl ⟨x,ipr ((cf _).trans hx.symm)⟩
      exact Or.inr ⟨z,ipr ((cg _).trans hz.symm)⟩
    rintro (⟨x,rfl⟩|⟨z,rfl⟩)
    · exact Or.inl ⟨x,cf x⟩
    exact Or.inr ⟨z,cg z⟩
  change Globe (Domain j e a pr) _
  rw [domain]
  refine sphere (b := b) pic f g injf injg ?_ ?_
  · intro z
    apply ipr
    rw [cf,cg]
    change j (U (1,RudolphCapPage.orient b z),1) = e (z,(a:ℂ))
    simpa [ringAt,RudolphCapPage.orient,Complex.real_smul] using tight z 1
  intro x z eq
  apply (tube.sphere _ (src z)).mp
  have mem : j (x,1) ∈ outer e a := by rw [L.cover]; exact Or.inr (mem_range_self _)
  rw [← cg,← eq,cf]
  exact mem.1

end Frontier.RudolphConnector9
end
