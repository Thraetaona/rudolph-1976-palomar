module

public import Frontier.RudolphBook4Frame.Statements
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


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
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
open Filter
namespace Frontier.RudolphBook4Frame

variable {f g : Local}

theorem frame : Frame_Stmt := by
  intro k d e r D T
  refine ⟨?_,?_,fun p hp => (T.sphere _ hp).mpr,fun p hp => (T.sphere _ hp).mp,T.smooth⟩
  · rintro ⟨z,x⟩ ⟨hz,hx⟩
    change x = 0 at hx
    subst x
    exact T.band ⟨le_of_eq hz,Metric.mem_closedBall_self T.pos.le⟩
  rw [← D.rim]
  ext p
  constructor
  · rintro ⟨⟨z,x⟩,⟨hz,hx⟩,rfl⟩
    change x = 0 at hx
    subst x
    exact ⟨z,hz,(T.zero _ (le_of_eq hz)).symm⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨(z,0),⟨hz,rfl⟩,T.zero _ (le_of_eq hz)⟩

theorem inverse (S : Smooth f) : Smooth f.symm := by
  intro p hp
  obtain ⟨s,i⟩ := S _ (f.symm.map_source hp)
  let D := (LinearEquiv.ofInjectiveOfFinrankEq
    (fderiv ℝ (⇑f) (f.symm p)).toLinearMap i rfl).toContinuousLinearEquiv
  have h : HasFDerivAt (⇑f) (D : E →L[ℝ] E) (f.symm p) :=
    (s.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨f.contDiffAt_symm hp h s,?_⟩
  rw [(f.hasFDerivAt_symm hp h).fderiv]
  exact D.symm.injective

theorem compose (S : Smooth f) (R : Smooth g) : Smooth (f.trans g) := by
  intro p hp
  obtain ⟨s,i⟩ := S _ hp.1
  obtain ⟨r,j⟩ := R (f p) hp.2
  refine ⟨r.comp p s,?_⟩
  change Function.Injective (fderiv ℝ (g ∘ f) p)
  rw [fderiv_comp p (r.differentiableAt one_ne_zero) (s.differentiableAt one_ne_zero)]
  exact j.comp i

theorem change : Change_Stmt := by
  intro k h g H G
  have c : h '' Core = g '' Core := H.center.trans G.center.symm
  have defined : Core ⊆ (h.trans g.symm).source := by
    intro p hp
    obtain ⟨q,hq,eq⟩ := (show h p ∈ g '' Core from c ▸ mem_image_of_mem _ hp)
    exact ⟨H.defined hp,show h p ∈ g.target from eq ▸ g.map_source (G.defined hq)⟩
  refine ⟨defined,?_,?_,compose H.smooth (inverse G.smooth)⟩
  · ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨q,hq,eq⟩ := (show h p ∈ g '' Core from c ▸ mem_image_of_mem _ hp)
      rw [OpenPartialHomeomorph.trans_apply,← eq,g.left_inv (G.defined hq)]
      exact hq
    intro hx
    obtain ⟨p,hp,eq⟩ := (show g x ∈ h '' Core from c.symm ▸ mem_image_of_mem _ hx)
    exact ⟨p,hp,by rw [OpenPartialHomeomorph.trans_apply,eq,g.left_inv (G.defined hx)]⟩
  intro p hp
  have l := g.symm.map_source hp.2
  have d : (g.symm (h p)).1 ∈ circle1 ↔ g (g.symm (h p)) ∈ sphere3 :=
    ⟨G.round _ l,G.sphere _ l⟩
  rw [g.right_inv (show h p ∈ g.target from hp.2)] at d
  exact d.trans ⟨H.sphere _ hp.1,H.round _ hp.1⟩

theorem reverse (C : Change f) : Change f.symm := by
  have a : Core ⊆ f.target := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := (show p ∈ f '' Core from C.center.symm ▸ hp)
    exact f.map_source (C.defined hq)
  refine ⟨a,?_,?_,inverse C.smooth⟩
  · ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨q,hq,rfl⟩ := (show x ∈ f '' Core from C.center.symm ▸ hx)
      rwa [f.left_inv (C.defined hq)]
    intro hp
    exact ⟨f p,C.center ▸ mem_image_of_mem _ hp,f.left_inv (C.defined hp)⟩
  intro x hx
  have e := (C.round _ (f.symm.map_source hx)).symm
  rwa [f.right_inv hx] at e

theorem core (C : Change f) {z} (hz : z ∈ circle1) : f (z,0) ∈ Core :=
  C.center ▸ mem_image_of_mem _ (show (z,0) ∈ Core from ⟨hz,rfl⟩)

theorem normal (C : Change f) {z} (hz : z ∈ circle1) (x : ℂ)
    (zero : (fderiv ℝ (⇑f) (z,0) (0,x)).2 = 0) : x = 0 := by
  let p : E := (z,0)
  have ps : p ∈ f.source := C.defined ⟨hz,rfl⟩
  let j : ℝ → E := fun t => (z,t • x)
  have start : j 0 = p := by simp [j,p]
  have jd : HasDerivAt j (0,x) 0 := by
    simpa using! (hasDerivAt_const (𝕜 := ℝ) 0 z).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const x)
  have df := ((C.smooth p ps).1.differentiableAt one_ne_zero).hasFDerivAt
  have dg := (((inverse C.smooth) _ (f.map_source ps)).1.differentiableAt one_ne_zero).hasFDerivAt
  let b := f ∘ j
  let y := fderiv ℝ (⇑f) p (0,x)
  have hb : HasDerivAt b y 0 := by
    unfold b
    have q : HasFDerivAt (⇑f) (fderiv ℝ (⇑f) p) (j 0) := start.symm ▸ df
    exact q.comp_hasDerivAt 0 jd
  let a : ℝ → E := fun t => ((b t).1,0)
  have ha : HasDerivAt a y 0 := by
    have h : HasDerivAt a (y.1,(0:ℂ)) 0 := hb.fst.prodMk (hasDerivAt_const (𝕜 := ℝ) 0 (0:ℂ))
    rwa [show (y.1,(0:ℂ)) = y from Prod.ext rfl zero.symm] at h
  have b0 : b 0 = f p := congrArg f start
  have a0 : a 0 = f p := Prod.ext (show (b 0).1 = (f p).1 from congrArg Prod.fst b0) (core C hz).2.symm
  have same : HasDerivAt (f.symm ∘ b) (fderiv ℝ (⇑f.symm) (f p) y) 0 :=
    (show HasFDerivAt (⇑f.symm) (fderiv ℝ (⇑f.symm) (f p)) (b 0)
      by rw [b0]; exact dg).comp_hasDerivAt 0 hb
  have he : HasDerivAt (f.symm ∘ a) (fderiv ℝ (⇑f.symm) (f p) y) 0 :=
    (show HasFDerivAt (⇑f.symm) (fderiv ℝ (⇑f.symm) (f p)) (a 0)
      by rw [a0]; exact dg).comp_hasDerivAt 0 ha
  have openj : ∀ᶠ t in 𝓝 (0:ℝ), j t ∈ f.source :=
    jd.continuousAt.eventually (f.open_source.mem_nhds (start.symm ▸ ps))
  have d₁ : HasDerivAt j (fderiv ℝ (⇑f.symm) (f p) y) 0 :=
    same.congr_of_eventuallyEq (openj.mono fun _ h => (f.left_inv h).symm)
  have d₂ : HasDerivAt (fun _ : ℝ => (0:ℂ)) (fderiv ℝ (⇑f.symm) (f p) y).2 0 := by
    have k : HasDerivAt (fun t => (f.symm (a t)).2) (fderiv ℝ (⇑f.symm) (f p) y).2 0 := he.snd
    apply k.congr_of_eventuallyEq
    filter_upwards [openj] with t ht
    have hh : (b t).1 ∈ circle1 := (C.round _ ht).mpr hz
    exact (show (f.symm ((b t).1,0)).2 = 0 from (core (reverse C) hh).2).symm
  exact (congrArg Prod.snd (jd.unique d₁)).trans
    (d₂.unique (hasDerivAt_const (𝕜 := ℝ) 0 (0:ℂ)))

theorem diagonal : Diagonal_Stmt := by
  intro f C z hz x
  refine ⟨normal C hz x,?_⟩
  intro h
  let p : E := (z,0)
  have ps : p ∈ f.source := C.defined ⟨hz,rfl⟩
  let v := fderiv ℝ (⇑f) p (x,0)
  have y : (0,v.2) = v := Prod.ext h.symm rfl
  have df := ((C.smooth p ps).1.differentiableAt one_ne_zero).hasFDerivAt
  have dg := (((inverse C.smooth) _ (f.map_source ps)).1.differentiableAt one_ne_zero).hasFDerivAt
  have inv : fderiv ℝ (⇑f.symm) (f p) v = (x,0) := by
    have e := (dg.comp p df).congr_of_eventuallyEq (show id =ᶠ[𝓝 p] f.symm ∘ f from
      (f.open_source.eventually_mem ps).mono fun _ h => (f.left_inv h).symm)
    exact DFunLike.congr_fun (e.unique (hasFDerivAt_id (𝕜 := ℝ) p)) (x,0)
  have q := core C hz
  have c : ((f p).1,(0:ℂ)) = f p := Prod.ext rfl (show (f p).2 = 0 from q.2).symm
  have m := normal (reverse C) (show (f p).1 ∈ circle1 from q.1) v.2
    (by rw [c,y,inv])
  have n : v = 0 := Prod.ext h m
  rw [n,map_zero] at inv
  exact (congrArg Prod.fst inv).symm

end Frontier.RudolphBook4Frame
end
