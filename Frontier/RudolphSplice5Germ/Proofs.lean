module

public import Frontier.RudolphSplice5Germ.Statements

@[expose] public section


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
open scoped ContDiff
namespace Frontier.RudolphSplice5Germ

theorem independent : Independent_Stmt := by
  rintro k T K ⟨h,H,read⟩
  have inj : InjOn h Core := by
    intro x hx y hy e
    rw [(H x hx).1,(H y hy).1] at e
    exact Prod.ext (K.injective hx.1 hy.1 e) ((show x.2 = 0 from hx.2).trans
      (show y.2 = 0 from hy.2).symm)
  obtain ⟨e,sub,eh,_,_⟩ := RudolphAmbientPatch.chart rfl core_compact inj
    (fun x hx => ⟨(H x hx).2.2.1.mono fun _ h => h.1,(H x hx).2.1⟩)
  let U := {x : E | ContDiffAt ℝ 1 h x ∧ Function.Injective (fderiv ℝ h x) ∧
    (h x ∈ sphere3 ↔ x.1 ∈ circle1)}
  let f := e.restr U
  have defn : (⇑f) = h := eh
  have dom : Core ⊆ f.source := by
    intro x hx
    obtain ⟨_,i,s,_⟩ := H x hx
    refine ⟨sub hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [s,(s.self_of_nhds.1.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds i)] with y sy iy
    exact ⟨sy.1.of_le (by simp),iy,sy.2⟩
  have facts (x) (hx : x ∈ f.source) : x ∈ U := interior_subset hx.2
  refine ⟨f,⟨dom,?_,?_,?_,?_⟩,?_⟩
  · rw [defn]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx.1,(H x hx).1.symm⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨(z,0),⟨hz,rfl⟩,(H (z,0) ⟨hz,rfl⟩).1⟩
  · intro x hx; rw [defn]; exact (facts _ hx).2.2.mpr
  · intro x hx; rw [defn]; exact (facts _ hx).2.2.mp
  · intro x hx; rw [defn]; exact ⟨(facts _ hx).1,(facts _ hx).2.1⟩
  rw [defn]
  exact read

private theorem regular {h f : E → E} {x : E}
    (m : f =ᶠ[𝓝 x] h) (inj : Function.Injective (fderiv ℝ h x))
    (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ h y ∧ (h y ∈ sphere3 ↔ y.1 ∈ circle1)) :
    Function.Injective (fderiv ℝ f x) ∧
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ (f y ∈ sphere3 ↔ y.1 ∈ circle1)) := by
  refine ⟨by rw [m.fderiv_eq]; exact inj,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr m,s] with y e a
  have q : f =ᶠ[𝓝 y] h := e
  exact ⟨a.1.congr_of_eventuallyEq q,by rw [q.eq_of_nhds]; exact a.2⟩

theorem join : Joint_Stmt := by
  rintro a b c T U S ⟨f,H,read⟩ ⟨g,G,read'⟩
  let u (x : E) := if 0 ≤ x.1.im then f x else g x
  refine ⟨u,?_,?_⟩
  · intro x hx
    have f₁ := H x hx
    have g₁ := G x hx
    have cont : ContinuousAt (fun y : E => y.1.im) x := by fun_prop
    rcases lt_trichotomy 0 x.1.im with p|p|p
    · have e : u =ᶠ[𝓝 x] f := by
        filter_upwards [cont.eventually (lt_mem_nhds p)] with y hy
        simp [u,show 0 ≤ y.1.im from le_of_lt hy]
      have q := regular e f₁.2.1 f₁.2.2.1
      exact ⟨e.eq_of_nhds.trans (f₁.1.trans (S.upper _ hx.1 p.le).2.symm),q.1,q.2,
        fun d => (p.ne' d).elim⟩
    · have eq : u =ᶠ[𝓝 x] RudolphSplice5Germ.base := by
        filter_upwards [f₁.2.2.2 p.symm,g₁.2.2.2 p.symm] with y k l
        simp [u,k,l]
      have e := eq.trans (f₁.2.2.2 p.symm).symm
      have q := regular e f₁.2.1 f₁.2.2.1
      exact ⟨e.eq_of_nhds.trans (f₁.1.trans (S.upper _ hx.1 p.le).2.symm),q.1,q.2,fun _ => eq⟩
    have e : u =ᶠ[𝓝 x] g := by
      filter_upwards [cont.eventually (gt_mem_nhds p)] with y hy
      simp [u,show ¬ 0 ≤ y.1.im from not_le_of_gt hy]
    have q := regular e g₁.2.1 g₁.2.2.1
    exact ⟨e.eq_of_nhds.trans (g₁.1.trans (S.lower _ hx.1 p.le).2.symm),q.1,q.2,
      fun d => (p.ne d).elim⟩
  filter_upwards [read,read'] with r tr ur
  intro z y hy
  simp only [joint,u,tr z y hy,ur z y hy]

end Frontier.RudolphSplice5Germ
end
