module

public import Frontier.RudolphBook4Axes.Statements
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
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear
open Filter
namespace Frontier.RudolphBook4Axes

variable {f : Local}

theorem core_compact : IsCompact Core := by
  have h : IsCompact circle1 := by
    simpa [circle1,Metric.sphere] using isCompact_sphere (0:ℂ) 1
  exact h.prod isCompact_singleton

theorem thin {U : Set E} (op : IsOpen U) (sub : Core ⊆ U) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ z ∈ circle1, ∀ y : ℂ, ‖y‖ ≤ a → (z,y) ∈ U := by
  have h : IsCompact circle1 := by
    simpa [circle1,Metric.sphere] using isCompact_sphere (0:ℂ) 1
  have germ : ∀ᶠ y in 𝓝 (0:ℂ), ∀ z ∈ circle1, (z,y) ∈ U := by
    apply h.eventually_forall_of_forall_eventually
    intro z hz
    exact continuous_swap.continuousAt.preimage_mem_nhds (op.mem_nhds (sub ⟨hz,rfl⟩))
  obtain ⟨r,p,q⟩ := Metric.nhds_basis_closedBall.mem_iff.mp germ
  filter_upwards [Ioo_mem_nhdsGT p] with a ha
  intro z hz y hy
  exact q (show y ∈ Metric.closedBall (0:ℂ) r by rw [Metric.mem_closedBall,dist_zero_right]; exact hy.trans ha.2.le) z hz

theorem projection : Projection_Stmt := by
  intro f C
  let F := fun p : E => ((f p).1,p.2)
  have ic : InjOn F Core := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩ ⟨u,y⟩ ⟨hu,hy⟩ h
    change x = 0 at hx
    change y = 0 at hy
    subst x y
    apply f.injOn (C.defined ⟨hz,rfl⟩) (C.defined ⟨hu,rfl⟩)
    exact Prod.ext (Prod.mk.inj h).1
      ((show (f (z,0)).2 = 0 from (core C hz).2).trans
        (show (f (u,0)).2 = 0 from (core C hu).2).symm)
  obtain ⟨U,op,sub,inj⟩ := ic.exists_isOpen_superset core_compact
    (fun _ h => (f.continuousAt (C.defined h)).fst.prodMk continuousAt_snd) (by
      rintro ⟨z,y⟩ ⟨hz,hy⟩
      change y = 0 at hy
      subst y
      have s := (C.smooth _ (C.defined (show (z,0) ∈ Core from ⟨hz,rfl⟩))).1
      have h : ContDiffAt ℝ 1 F (z,0) := s.fst.prodMk contDiffAt_snd
      have i : Function.Injective (fderiv ℝ F (z,0)) := by
        have e := (s.differentiableAt one_ne_zero).hasFDerivAt.fst.prodMk hasFDerivAt_snd
        unfold F
        rw [e.fderiv]
        intro x y eq
        have a : (fderiv ℝ (⇑f) (z,0) x).1 = (fderiv ℝ (⇑f) (z,0) y).1 :=
          (Prod.mk.inj eq).1
        have b : x.2 = y.2 := (Prod.mk.inj eq).2
        apply Prod.ext _ b
        apply sub_eq_zero.mp
        apply (diagonal C z hz _).2
        rw [show (x.1-y.1,(0:ℂ)) = x-y from Prod.ext rfl (sub_eq_zero.mpr b).symm,
          map_sub,Prod.fst_sub,sub_eq_zero]
        exact a
      let L := (LinearEquiv.ofInjectiveOfFinrankEq
        (fderiv ℝ F (z,0)).toLinearMap i rfl).toContinuousLinearEquiv
      have df : HasStrictFDerivAt F (L : E →L[ℝ] E) (z,0) := h.hasStrictFDerivAt_fderiv one_ne_zero
      let b := df.toOpenPartialHomeomorph F
      exact ⟨_,b.open_source.mem_nhds df.mem_toOpenPartialHomeomorph_source,b.injOn⟩)
  filter_upwards [thin op sub,thin f.open_source C.defined,self_mem_nhdsWithin] with a hu hs ha
  have ps : 0 < a := ha
  have mem (p : Torus) : tip p a ∈ f.source :=
    hs _ (Circle.norm_coe p.1) _ (RudolphBook4Collar.norm ps _).le
  have im {x} (hx : x ∈ f.source) (h : x.1 ∈ circle1) : (f x).1 ∈ Metric.sphere (0:ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact (C.round x hx).mpr h
  let q : C(Torus,Circle) :=
    ⟨fun p => ⟨(f (tip p.swap a)).1,im (mem p.swap) (Circle.norm_coe _)⟩,by
      apply Continuous.subtype_mk
      apply Continuous.fst
      exact f.continuousOn.comp_continuous
        (show Continuous (fun p : Torus => tip p.swap a) by unfold tip; fun_prop) (fun _ => mem _)⟩
  refine ⟨q,?_,?_,fun _ _ => rfl⟩
  · intro w z u h
    have good (z) : tip (z,w) a ∈ U := hu _ (Circle.norm_coe _) _
      (RudolphBook4Collar.norm ps _).le
    have d := inj (good z) (good u) (Prod.ext (congrArg Subtype.val h) rfl)
    exact Circle.ext (Prod.mk.inj d).1
  apply disk
  let j : ↥disk2 → E := fun y => (1,a • y.val)
  have hj (y) : j y ∈ f.source := by
    apply hs _ norm_one
    rw [norm_smul,Real.norm_of_nonneg ps.le]
    exact mul_le_of_le_one_right ps.le y.property
  let g : C(↥disk2,Circle) := ⟨fun y => ⟨(f (j y)).1,im (hj y) norm_one⟩,by
    apply Continuous.subtype_mk
    apply Continuous.fst
    exact f.continuousOn.comp_continuous (show Continuous j by unfold j; fun_prop) hj⟩
  exact ⟨g,fun _ => rfl⟩

private def V (f : Local) (p : Torus) (t : ℝ) : ℂ :=
  (fderiv ℝ (⇑f) (tip p t) (0,(p.2:ℂ))).2

private def dot (x y : ℂ) := x.re * y.re + x.im * y.im

theorem start (C : Change f) (p : Torus) : height f p 0 = 0 := by
  have h : (f ((p.1:ℂ),0)).2 = 0 := (core C (Circle.norm_coe p.1)).2
  simp [height,tip,h]

private theorem positive (C : Change f) : ∀ᶠ c in 𝓝[>] (0:ℝ),
    ∀ p s t, s ∈ Icc 0 c → t ∈ Icc 0 c →
    tip p s ∈ f.source ∧ 0 < dot (V f p s) (V f p t) := by
  let X := (ℝ × ℝ) × Torus
  have h : ∀ᶠ x in 𝓝 ((0,0):ℝ × ℝ), ∀ p ∈ (univ : Set Torus),
      tip p x.1 ∈ f.source ∧ 0 < dot (V f p x.1) (V f p x.2) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro p _
    let y : X := ((0,0),p)
    have m : tip p 0 ∈ f.source := by
      apply C.defined
      exact ⟨Circle.norm_coe _,by change (0:ℝ) • (p.2:ℂ) = 0; simp⟩
    have n : V f p 0 ≠ 0 := by
      intro v
      apply Circle.coe_ne_zero p.2
      apply (diagonal C _ (Circle.norm_coe p.1) _).1
      simpa only [V,tip,zero_smul] using v
    have dn : 0 < dot (V f p 0) (V f p 0) := Complex.normSq_pos.mpr n
    have good (s : X → ℝ) (cs : Continuous s) (e : s y = 0) :
        ContinuousAt (fun x : X => V f x.2 (s x)) y := by
      have cf : ContinuousAt (fun x : X => fderiv ℝ (⇑f) (tip x.2 (s x))) y :=
        ((C.smooth _ m).1.continuousAt_fderiv one_ne_zero).comp_of_eq
          (show Continuous (fun x : X => tip x.2 (s x)) by unfold tip; fun_prop).continuousAt
          (by rw [e])
      exact (cf.clm_apply (show Continuous (fun x : X => ((0:ℂ),(x.2.2:ℂ))) by
        fun_prop).continuousAt).snd
    have d : ContinuousAt (fun x : X => dot (V f x.2 x.1.1) (V f x.2 x.1.2)) y := by
      have a := good _ continuous_fst.fst rfl
      have b := good _ continuous_fst.snd rfl
      exact (show Continuous (fun p : E => dot p.1 p.2) by unfold dot; fun_prop).continuousAt.comp
        (a.prodMk b)
    exact ((show Continuous (fun x : X => tip x.2 x.1.1) by unfold tip; fun_prop).continuousAt.eventually
      (f.open_source.eventually_mem m)).and (d.eventually (lt_mem_nhds dn))
  obtain ⟨r,p,q⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT p] with c hc
  intro z s t hs ht
  apply q (a := (s,t)) _ z (mem_univ _)
  rw [show ((0,0):ℝ × ℝ) = 0 from rfl,Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (by simpa [abs_of_nonneg hs.1] using hs.2.trans hc.2.le)
    (by simpa [abs_of_nonneg ht.1] using ht.2.trans hc.2.le)

theorem rays : Rays_Stmt := by
  intro f C
  filter_upwards [positive C] with c h
  intro p t ht
  refine ⟨(h p t t ht ht).1,?_⟩
  let Y (s : ℝ) := (f (tip p s)).2
  have dy (s) (hs : s ∈ Icc 0 c) : HasDerivAt Y (V f p s) s := by
    have dp : HasDerivAt (tip p) ((0:ℂ),(p.2:ℂ)) s := by
      simpa [tip] using! (hasDerivAt_const (𝕜 := ℝ) s (p.1:ℂ)).prodMk
        ((hasDerivAt_id' s).smul_const (p.2:ℂ))
    exact (((C.smooth _ (h p s s hs hs).1).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      s dp).snd
  have re (s) (hs : s ∈ Icc 0 c) :
      HasDerivAt (fun x => (Y x).re) (V f p s).re s :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (dy s hs)
  have im (s) (hs : s ∈ Icc 0 c) :
      HasDerivAt (fun x => (Y x).im) (V f p s).im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (dy s hs)
  have inside (s) (hs : s ∈ interior (Icc 0 c)) : 0 < dot (V f p s) (Y s) := by
    have mono : StrictMonoOn (fun t => dot (V f p s) (Y t)) (Icc 0 c) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun t ht => ((show Continuous (dot (V f p s)) by
          unfold dot; fun_prop).continuousAt.comp (dy t ht).continuousAt).continuousWithinAt
      intro u hu
      have b := interior_subset hu
      have dd : HasDerivAt (fun t => dot (V f p s) (Y t)) (dot (V f p s) (V f p u)) u :=
        ((re u b).const_mul _).add ((im u b).const_mul _)
      rw [dd.deriv]
      exact (h p s u (interior_subset hs) b).2
    have l := mono (left_mem_Icc.mpr (ht.1.trans ht.2)) (interior_subset hs)
      ((show s ∈ Ioo 0 c by rwa [interior_Icc] at hs).1)
    have zero : Y 0 = 0 := norm_eq_zero.mp (start C p)
    simpa [zero,dot] using l
  have mono : StrictMonoOn (fun t => Complex.normSq (Y t)) (Icc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (Complex.continuous_normSq.continuousAt.comp (dy t ht).continuousAt).continuousWithinAt
    intro u hu
    have b := interior_subset hu
    have dd : HasDerivAt (fun t => Complex.normSq (Y t)) (2 * dot (V f p u) (Y u)) u := by
      have k := ((re u b).mul (re u b)).add ((im u b).mul (im u b))
      convert k using 1
      · rfl
      unfold dot
      ring
    rw [dd.deriv]
    exact mul_pos (by norm_num) (inside _ hu)
  intro x hx y hy lt
  have k := mono hx hy lt
  change Complex.normSq (Y x) < Complex.normSq (Y y) at k
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)] at k
  exact k

end Frontier.RudolphBook4Axes
end
