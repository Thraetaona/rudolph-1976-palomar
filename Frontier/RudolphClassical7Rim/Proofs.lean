module

public import Frontier.RudolphClassical7Rim.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
namespace Frontier.RudolphClassical7Rim

theorem cir : IsCompact circle1 := by
  simpa [circle1,Metric.sphere] using isCompact_sphere (0:ℂ) 1

theorem smooth {f : Loop} (h : SmoothNear circle1 f) {z} (hz : z ∈ circle1) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y := by
  obtain ⟨_,op,sub,s⟩ := h
  filter_upwards [op.mem_nhds (sub hz)] with y hy
  exact s.contDiffAt (op.mem_nhds hy)

theorem radial {f : Loop} (h : SmoothNear circle1 f) (z) (hz : z ∈ circle1)
    (q : ∀ y ∈ circle1, radiusSq (f y) = 1) :
    fderiv ℝ (radiusSq ∘ f) z (I*z) = 0 := by
  have d : HasDerivAt (fun t => wheel t*z) (I*z) 0 := by
    simpa [wheel] using! (wheel_deriv 0).mul_const z
  have e : wheel 0 * z = z := by simp [wheel]
  have D := (rsmooth.contDiffAt.comp z (smooth h hz).self_of_nhds).differentiableAt (by simp)
  have g := D.hasFDerivAt.comp_hasDerivAt_of_eq 0 d e.symm
  exact g.unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
    (.of_forall fun t => q _ (spin hz t)))

theorem readRim : Read_Stmt := by
  intro k d K h
  obtain ⟨r,sr,rd⟩ := read k K
  let T := fun x => radiusSq x • dir (r x)
  let j := T ∘ d
  have st {z} (hz : z ∈ circle1) : ∀ᶠ x in 𝓝 (k z), ContDiffAt ℝ ∞ T x ∧
      ‖T x‖ = radiusSq x := by
    have e : r (k z) ≠ 0 := by rw [rd z hz]; exact cnz hz
    filter_upwards [sr.continuous.continuousAt.eventually_ne e] with x hx
    have a : ContDiffAt ℝ ∞ (fun y => dir (r y)) x :=
      (((sr.contDiffAt.norm ℂ hx).inv (norm_ne_zero_iff.mpr hx)).smul sr.contDiffAt)
    refine ⟨rsmooth.contDiffAt.smul a,?_⟩
    rw [show T x = radiusSq x • dir (r x) from rfl,norm_smul,
      show ‖dir (r x)‖ = 1 from dmem hx,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ radiusSq x from add_nonneg (normSq_nonneg _) (normSq_nonneg _))]
  have sj {z} (hz : z ∈ circle1) : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ j y ∧
      ‖j y‖ = radiusSq (d y) := by
    have q := st hz
    rw [← h.2.1 hz] at q
    filter_upwards [smooth h.1 hz,(smooth h.1 hz).self_of_nhds.continuousAt.eventually q]
      with x a b
    exact ⟨b.1.comp x a,b.2⟩
  have fix (z) (hz : z ∈ circle1) : j z = z := by
    rw [show j z = radiusSq (d z) • dir (r (d z)) from rfl,h.2.1 hz,
      show radiusSq (k z) = 1 from K.round hz,rd z hz,dc hz,one_smul]
  have rank (z) (hz : z ∈ circle1) : Function.Injective (fderiv ℝ j z) := by
    have a := (sj hz).self_of_nhds.1.differentiableAt (by simp)
    have ang : fderiv ℝ j z (I*z) = I*z := by
      have d' : HasDerivAt (fun t => wheel t*z) (I*z) 0 := by
        simpa [wheel] using! (wheel_deriv 0).mul_const z
      have e : wheel 0 * z = z := by simp [wheel]
      have g := a.hasFDerivAt.comp_hasDerivAt_of_eq 0 d' e.symm
      exact g.unique (d'.congr_of_eventuallyEq (.of_forall fun t => fix _ (spin hz t)))
    have norm : fderiv ℝ (radiusSq ∘ d) z =
        (fderiv ℝ (fun z : ℂ => ‖z‖) (j z)).comp (fderiv ℝ j z) := by
      have eq : (fun z : ℂ => ‖z‖) ∘ j =ᶠ[𝓝 z] radiusSq ∘ d := (sj hz).mono fun _ q => q.2
      rw [← eq.fderiv_eq]
      exact fderiv_comp _ ((contDiffAt_id.norm ℂ
        (show j z ≠ 0 by rw [fix z hz]; exact cnz hz)).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)) a
    have zero (v) (e : fderiv ℝ j z v = 0) : v = 0 := by
      let x := v/z
      have eq : v = x.re • z + x.im • (I*z) := by
        rw [real_smul,real_smul,← mul_assoc,← add_mul,re_add_im]
        exact (div_mul_cancel₀ _ (cnz hz)).symm
      have nn : fderiv ℝ (radiusSq ∘ d) z v = 0 := by
        rw [norm,ContinuousLinearMap.comp_apply,e,map_zero]
      rw [eq,map_add,map_smul,map_smul,radial h.1 z hz (fun y hy => by rw [h.2.1 hy];exact K.round hy),
        smul_zero,add_zero,smul_eq_mul] at nn
      have zr := (mul_eq_zero.mp nn).resolve_right (h.2.2 z hz).ne'
      rw [eq,zr,zero_smul,zero_add,map_smul,ang] at e
      rw [eq,zr,zero_smul,zero_add,e]
    exact fun v w e => sub_eq_zero.mp (zero _ (by rw [map_sub,e,sub_self]))
  obtain ⟨e,sub,ef,_,es⟩ := chart rfl cir (show InjOn j circle1 from
    fun _ a _ b eq => (fix _ a).symm.trans (eq.trans (fix _ b)))
      (fun z hz => ⟨(sj hz).mono fun _ b => b.1,rank z hz⟩)
  refine ⟨e.symm ∘ T,?_⟩
  intro z hz
  have tk : T (k z) = e z := by rw [ef,← h.2.1 hz];rfl
  have vt := e.map_source (sub hz)
  rw [← tk] at vt
  constructor
  · filter_upwards [st hz,(st hz).self_of_nhds.1.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds vt)] with x hx tx
    refine ⟨(es.contDiffAt (e.open_target.mem_nhds tx)).comp x hx.1,?_⟩
    intro r
    have m : T x ∈ circle1 := hx.2.trans r
    have b := e.left_inv (sub m)
    rw [ef,fix _ m] at b
    rw [Function.comp_apply,b]
    exact m
  filter_upwards [e.open_source.mem_nhds (sub hz)] with y hy
  have b := e.left_inv hy
  rw [ef] at b
  exact b

theorem extend : Extend_Stmt := by
  intro k d K h Δ s f
  obtain ⟨r,H⟩ := readRim K h
  let C := k '' circle1
  have cl : IsClosed C := (cir.image_of_continuousOn fun z hz =>
    (ksmooth K hz).continuousAt.continuousWithinAt).isClosed
  let g := Δ ∘ r
  let S := {x | ContDiffAt ℝ ∞ g x ∧ (x ∈ sphere3 → g x = 0)}
  have m : C ⊆ interior S := by
    rintro _ ⟨z,hz,rfl⟩
    have u := H z hz
    have a := u.2.self_of_nhds
    rw [h.2.1 hz] at a
    have e := smooth s hz
    rw [← a] at e
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [u.1,u.1.self_of_nhds.1.continuousAt.eventually e] with x hx dx
    exact ⟨dx.comp x hx.1,fun y => f (hx.2 y)⟩
  obtain ⟨V,o,v,l⟩ := normal_exists_closure_subset cl isOpen_interior m
  obtain ⟨U,b,c,j⟩ := normal_exists_closure_subset cl o v
  obtain ⟨β,B,_,sup,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) o isClosed_closure j
  let P := fun x => β x • g x
  have zero {x} (e : x ∉ V) : P x = 0 := by
    have a : β x = 0 := by
      by_contra u
      exact e (sup ▸ (show x ∈ Function.support β from u))
    simp [P,a]
  refine ⟨P,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro x
    by_cases e : x ∈ closure V
    · exact B.contDiffAt.smul (show x ∈ S from interior_subset (l e)).1
    apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds e] with y hy
    exact zero (fun m => hy (subset_closure m))
  · intro x hx
    by_cases e : x ∈ V
    · have a := (show x ∈ S from interior_subset (l (subset_closure e))).2 hx
      simp [P,a]
    exact zero e
  intro z hz
  have y : d z ∈ U := c ⟨z,hz,(h.2.1 hz).symm⟩
  filter_upwards [(H z hz).2,(smooth h.1 hz).self_of_nhds.continuousAt.preimage_mem_nhds
    (b.mem_nhds y)] with x e q
  simp [P,(one _).mp (subset_closure q),g,e]

end Frontier.RudolphClassical7Rim
end

