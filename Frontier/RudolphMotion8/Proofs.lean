module

public import Frontier.RudolphMotion8.Statements

@[expose] public section


set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
open Frontier.RudolphBook4Model
open Frontier.RudolphAmbientMove Frontier.RudolphAmbientTransport
open Frontier.RudolphAmbient Frontier.RudolphForest8
namespace Frontier.RudolphMotion8

theorem mobility : Lift_Stmt := by
  rintro k l T R iso B ⟨h,H,mid,det,out,read⟩
  obtain ⟨F,G,mv,car⟩ := ambient k l iso
  obtain ⟨e,sub,_,fe,_,info,_⟩ := germ mv.1 1
  let f := atTime F 1
  have sf := (mv.1 1).1
  have sg := (mv.1 1).2
  have sb : sphere3 ⊆ ball4 := fun _ h => le_of_eq h
  have inj : InjOn f sphere3 := (inj sf).mono sb
  have ct : ContinuousOn f sphere3 := fun _ h =>
    (RudolphAmbient.smooth sf (sb h)).continuousAt.continuousWithinAt
  have rt : MapsTo f sphere3 sphere3 := fun _ h => sphere sf h
  have on (x : E) (hx : x ∈ sphere3) :
      f x ∈ RudolphBookSatellite.outside (f ∘ T) R ↔ x ∈ RudolphBookSatellite.outside T R := by
    constructor
    · intro p
      refine ⟨hx,?_⟩
      rintro ⟨v,hv,rfl⟩
      exact p.2 ⟨v,hv,rfl⟩
    intro p
    refine ⟨rt hx,?_⟩
    rintro ⟨v,hv,eq⟩
    exact p.2 ⟨v,hv,inj (B.round (show ‖v.2‖ ≤ R from le_of_lt hv)) hx eq⟩
  have cov : RudolphBookSatellite.outside (f ∘ T) R = f '' RudolphBookSatellite.outside T R := by
    ext x
    constructor
    · intro hx
      have a : f (G (1,x)) = x := undo sg (sb hx.1)
      exact ⟨_,(on _ (sphere sg hx.1)).mp (a.symm ▸ hx),a⟩
    rintro ⟨x,hx,rfl⟩
    exact (on _ hx.1).mpr hx
  have hB : RudolphBookSatellite.Tube (f ∘ T) R :=
    ⟨B.pos,ct.comp B.cont B.round,inj.comp B.inj B.round,rt.comp B.round,
      by rw [cov]; exact B.compact.image_of_continuousOn (ct.mono sdiff_subset)⟩
  have sE : Smooth e := fun x hx => ⟨(info x hx).2.1.of_le (by simp),(info x hx).2.2⟩
  have hf : RudolphBook4Frame.Frame l (h.trans e) := by
    have rel (p : E) (hp : p ∈ (h.trans e).source) :
        h.trans e p ∈ sphere3 ↔ p.1 ∈ circle1 := by
      have eq := (info (h p) hp.2).1
      change radiusSq (e (h p)) = 1 ↔ _
      rw [eq]
      exact ⟨H.sphere _ hp.1,H.round _ hp.1⟩
    refine ⟨fun p hp => ⟨H.defined hp,sub (sb (H.round _ (H.defined hp) hp.1))⟩,?_,
      fun p hp => (rel p hp).mpr,fun p hp => (rel p hp).mp,RudolphBook4Frame.compose H.smooth sE⟩
    change (e ∘ h) '' Core = _
    rw [image_comp,H.center,fe,← image_comp]
    exact (show EqOn (atTime F 1 ∘ k) l circle1 from fun _ h => car _ h).image_eq
  refine ⟨f,ct.mono sdiff_subset,inj.mono sdiff_subset,cov,hB,h.trans e,hf,?_,?_,?_,?_⟩
  · intro z
    rw [OpenPartialHomeomorph.trans_apply,fe,mid]
    exact car _ (Circle.norm_coe _)
  · let x : E := (1,0)
    have m : x ∈ h.source := H.defined ⟨by simp [x,circle1],rfl⟩
    have q : h x ∈ sphere3 := H.round x m (by simp [x,circle1])
    have d := (info _ (sub (sb q))).2.1.differentiableAt (by simp)
    change 0 < (fderiv ℝ (e ∘ h) x).det
    rw [fderiv_comp x d ((H.smooth x m).1.differentiableAt one_ne_zero)]
    change 0 < LinearMap.det ((fderiv ℝ (⇑e) (h x)).toLinearMap.comp (fderiv ℝ (⇑h) x).toLinearMap)
    rw [LinearMap.det_comp,fe]
    exact mul_pos (RudolphJacobi8.motion mv _ q) det
  · let x : E := (1,0)
    have m : x ∈ h.source := H.defined ⟨by simp [x,circle1],rfl⟩
    have q := sub (sb (H.round x m (by simp [x,circle1])))
    have eq : radiusSq ∘ (⇑(h.trans e)) =ᶠ[𝓝 x] radiusSq ∘ (⇑h) := by
      filter_upwards [(h.continuousAt m).eventually (e.open_source.eventually_mem q)] with p hp
      exact (info _ hp).1
    rw [eq.fderiv_eq]
    exact out
  filter_upwards [read] with c hc
  intro z y hy
  rw [OpenPartialHomeomorph.trans_apply,fe,← hc _ _ hy]
  rfl

theorem travel : Travel_Stmt := RudolphForest8.move mobility

end Frontier.RudolphMotion8
end
