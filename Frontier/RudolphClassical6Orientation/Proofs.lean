module

public import Frontier.RudolphClassical6Orientation.Statements
public import Mathlib.Analysis.Calculus.Deriv.Linear

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth Frontier.RudolphZZNeat
noncomputable section

namespace Frontier.RudolphClassical6Orientation
open Frontier.RudolphAmbientOriented Frontier.RudolphSmoothReparam Frontier.RudolphAmbientTransport
open scoped ComplexConjugate
open Topology

-- Local lifting and inverse charts adapted from AmbientOriented.
private lemma unit_w (x : ℝ) : wheel x ∈ circle1 := Circle.norm_coe _

private lemma wheel_arg {z : ℂ} (hz : z ∈ circle1) : wheel z.arg = z := by
  have h := norm_mul_exp_arg_mul_I z
  rw [show ‖z‖ = 1 from hz,ofReal_one,one_mul] at h
  exact h

private lemma wheel_deriv (x : ℝ) : HasDerivAt wheel (I * wheel x) x := by
  have d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using! (ofRealCLM.hasDerivAt (x := x))
  change HasDerivAt (fun t : ℝ => Complex.exp (t * I)) (I * Complex.exp (x * I)) x
  simpa [mul_comm] using! (d.mul_const I).cexp

private lemma wheel_smooth : ContDiff ℝ ∞ wheel := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have ho : AnalyticAt ℝ (fun v : ℝ => (v : ℂ) * I) x :=
    (ofRealCLM.analyticAt x).mul analyticAt_const
  exact ((analyticAt_cexp (z := ↑x * I)).restrictScalars (𝕜 := ℝ) |>.comp_of_eq ho rfl).contDiffAt

private lemma smooth_k {k : Loop} (h : Knot k) {z : ℂ} (hz : z ∈ circle1) :
    ContDiffAt ℝ ∞ k z := by
  obtain ⟨_,ho,hs,hd⟩ := h.smooth
  exact hd.contDiffAt (ho.mem_nhds (hs hz))

private lemma lifted_continuous {k l : Loop} (hk : Knot k) (hl : Knot l)
    (e : ∀ z ∈ circle1, ∃ w ∈ circle1, k z = l w) :
    ∃ v : ℝ → ℝ, Continuous v ∧ ∀ x, k (wheel x) = l (wheel (v x)) := by
  have q : ∀ x, ∃ w : Circle, k (wheel x) = l w := by
    intro x
    obtain ⟨w,hw,he⟩ := e _ (unit_w x)
    exact ⟨⟨w,by simpa [Submonoid.unitSphere,Metric.mem_sphere] using (show ‖w‖ = 1 from hw)⟩,he⟩
  choose c he using q
  have emb : IsEmbedding (fun w : Circle => l w) := by
    have hc : Continuous (fun w : Circle => l w) := by
      apply continuous_iff_continuousAt.mpr
      intro w
      exact (smooth_k hl (Circle.norm_coe w)).continuousAt.comp continuous_subtype_val.continuousAt
    exact (hc.isClosedEmbedding (fun x y eq => Subtype.ext
      (hl.injective (Circle.norm_coe x) (Circle.norm_coe y) eq))).isEmbedding
  have cc : Continuous c := by
    apply emb.continuous_iff.mpr
    rw [show (fun w : Circle => l w) ∘ c = k ∘ wheel from funext fun x => (he x).symm]
    exact continuous_iff_continuousAt.mpr fun x =>
      (smooth_k hk (unit_w x)).continuousAt.comp wheel_smooth.continuous.continuousAt
  obtain ⟨u,hu⟩ := Circle.exp_surjective (c 0)
  obtain ⟨v,⟨_,hv⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨c,cc⟩ 0 u hu
  exact ⟨v,v.continuous,fun x => (he x).trans (congrArg (fun w : Circle => l w)
    (congrFun hv x).symm)⟩

private lemma local_smooth {F G v : ℝ → ℝ} {x : ℝ} (hv : Continuous v)
    (eq : ∀ y, G y = F (v y)) (sf : ContDiffAt ℝ ∞ F (v x)) (sg : ContDiffAt ℝ ∞ G x)
    {a b : ℝ} (fa : HasDerivAt F a (v x)) (_gb : HasDerivAt G b x)
    (pa : 0 < a) : ContDiffAt ℝ ∞ v x := by
  let f := fun y => a⁻¹ * F y
  let g := fun y => a⁻¹ * G y
  have h : ContDiffAt ℝ ∞ f (v x) := contDiffAt_const.mul sf
  have d : HasDerivAt f 1 (v x) := by
    simpa [f,pa.ne'] using fa.const_mul a⁻¹
  have df : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ)
      (v x) := by
    apply d.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    simp
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let inv := h.localInverse df nz
  have ih : ContDiffAt ℝ ∞ inv (f (v x)) := h.to_localInverse df nz
  have left : ∀ᶠ y in 𝓝 (v x), inv (f y) = y :=
    (h.hasStrictFDerivAt' df nz).eventually_left_inverse
  have ve : v =ᶠ[𝓝 x] inv ∘ g := by
    filter_upwards [hv.continuousAt.tendsto.eventually left] with y hy
    simpa only [Function.comp_apply,g,eq,f] using hy.symm
  have gh : ContDiffAt ℝ ∞ g x := contDiffAt_const.mul sg
  have gg : g x = f (v x) := by simp only [g,f,eq]
  rw [← gg] at ih
  exact (ih.comp x gh).congr_of_eventuallyEq ve

private lemma dkw {k : Loop} (hk : Knot k) (x : ℝ) :
    HasDerivAt (k ∘ wheel) (tangent k (wheel x)) x :=
  ((smooth_k hk (unit_w x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (wheel_deriv x)

private lemma skw {k : Loop} (hk : Knot k) (x : ℝ) :
    ContDiffAt ℝ ∞ (k ∘ wheel) x := (smooth_k hk (unit_w x)).comp _ wheel_smooth.contDiffAt


private lemma circle_conj : MapsTo conjCLE circle1 circle1 := by
  intro z hz
  simpa [circle1] using hz

private lemma rev_image (k : Loop) : Reverse k '' circle1 = k '' circle1 := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,circle_conj hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,circle_conj hz,by simp [Reverse]⟩

private lemma rev_tan {k : Loop} (h : Knot k) (z) (hz : z ∈ circle1) :
    tangent (Reverse k) z = -tangent k (conj z) := by
  have hd := (smooth_k h (circle_conj hz)).differentiableAt (by simp)
  have he := hd.hasFDerivAt.comp z (conjCLE.hasFDerivAt (x := z))
  unfold tangent Reverse
  rw [he.fderiv,ContinuousLinearMap.comp_apply]
  simp [map_mul]

theorem sign : Sign_Stmt := by
  intro k l hk hl h
  have e : ∀ z ∈ circle1, ∃ w ∈ circle1, k z = l w := by
    intro z hz
    have m : k z ∈ l '' circle1 := h ▸ mem_image_of_mem _ hz
    obtain ⟨w,hw,he⟩ := m
    exact ⟨w,hw,he.symm⟩
  obtain ⟨v,hv,eq⟩ := lifted_continuous hk hl e
  have regular (x : ℝ) : ContDiffAt ℝ ∞ v x := by
    have n := norm_pos_iff.mpr (hl.regular _ (unit_w (v x)))
    obtain ⟨P,_,pe⟩ := exists_dual_vector ℝ (tangent l (wheel (v x))) n.ne'
    let A := P ∘ l ∘ wheel
    let B := P ∘ k ∘ wheel
    have eq' (y : ℝ) : B y = A (v y) := congrArg P (eq y)
    apply local_smooth hv eq' (P.contDiff.contDiffAt.comp _ (skw hl _))
      (P.contDiff.contDiffAt.comp _ (skw hk _))
      (P.hasFDerivAt.comp_hasDerivAt _ (dkw hl _))
      (P.hasFDerivAt.comp_hasDerivAt _ (dkw hk _))
    · rwa [pe]
  have dv (x) : tangent k (wheel x) = deriv v x • tangent l (wheel (v x)) := by
    have a := (dkw hl (v x)).scomp x ((regular x).differentiableAt (by simp)).hasDerivAt
    have b : k ∘ wheel = (l ∘ wheel) ∘ v := funext eq
    rw [← b] at a
    exact (dkw hk x).unique a
  have nz (x) : deriv v x ≠ 0 := by
    intro j
    exact hk.regular _ (unit_w x) (by rw [dv,j,zero_smul])
  have cv := (contDiff_iff_contDiffAt.mpr regular).continuous_deriv (by simp)
  have align (z) (hz : z ∈ circle1) (w) (hw : w ∈ circle1) (e : k z = l w) :
      tangent k z = deriv v z.arg • tangent l w := by
    have a : wheel (v z.arg) = w := hl.injective (unit_w _) hw
      ((eq _).symm.trans (by rw [wheel_arg hz,e]))
    simpa only [wheel_arg hz,a] using dv z.arg
  by_cases pos : ∀ x, 0 < deriv v x
  · exact .inl ⟨h,fun z hz w hw q => ⟨_,pos z.arg,align z hz w hw q⟩⟩
  · push Not at pos
    obtain ⟨x,hx⟩ := pos
    have neg (y) : deriv v y < 0 := by
      by_contra! gt
      obtain ⟨u,hu⟩ := intermediate_value_univ x y cv (show 0 ∈ Icc _ _ from ⟨hx,gt⟩)
      exact nz u hu
    refine .inr ⟨h.trans (rev_image _).symm,?_⟩
    intro z hz w hw he
    refine ⟨_,neg_pos.mpr (neg z.arg),?_⟩
    rw [rev_tan hl w hw,neg_smul,smul_neg,neg_neg]
    exact align z hz _ (circle_conj hw) he

private lemma knot {k d : Loop} (h : Disk k d) : Knot d := by
  have s : circle1 ⊆ disk2 := fun _ hz => le_of_eq hz
  obtain ⟨U,o,u,p⟩ := h.smooth
  refine ⟨⟨_,o,s.trans u,p⟩,fun z hz => (h.proper _ (s hz)).mpr hz,h.injective.mono s,?_⟩
  intro z hz
  have nz : z ≠ 0 := fun e => by simp [e,circle1] at hz
  exact (map_ne_zero_iff _ (h.immersion _ (s hz))).mpr (mul_ne_zero I_ne_zero nz)

theorem change : Change_Stmt := by
  intro k d h
  obtain ⟨u,ho,hs,hc⟩ := h.smooth
  have D : MapsTo conjCLE disk2 disk2 := by
    intro z hz
    simpa [disk2] using hz
  refine ⟨knot h,⟨?_,?_,?_,h.inside.comp D,?_,(rev_image _).trans h.rim⟩,rev_tan (knot h)⟩
  · exact ⟨conjCLE ⁻¹' u,ho.preimage conjCLE.continuous,fun _ hz => hs (D hz),
      hc.comp conjCLE.contDiff.contDiffOn (fun _ hz => hz)⟩
  · intro z hz w hw e
    exact conjCLE.injective (h.injective (D hz) (D hw) e)
  · intro z hz x y e
    have hd := (hc.contDiffAt (ho.mem_nhds (hs (D hz)))).differentiableAt (by simp)
    have he := hd.hasFDerivAt.comp z (conjCLE.hasFDerivAt (x := z))
    rw [Reverse,he.fderiv] at e
    exact conjCLE.injective (h.immersion _ (D hz) e)
  · intro z hz
    unfold Reverse
    simpa [circle1] using h.proper _ (D hz)

theorem match_boundary : Match_Stmt := by
  intro k d hk hd
  obtain ⟨kn,rv,_⟩ := change k d hd
  obtain ⟨a,ha,o⟩ : ∃ a, Disk k a ∧ Oriented k a := by
    rcases sign k d hk kn hd.rim.symm with u | u
    · exact ⟨_,hd,u⟩
    · exact ⟨_,rv,u⟩
  have tr := (orient _ _ hk (knot ha) o).2
  obtain ⟨F,G,m,c,pr⟩ := disks _ _ (knot ha) (.rel _ _ tr)
  have same : Disk a a :=
    ⟨ha.smooth,ha.injective,ha.immersion,ha.inside,ha.proper,rfl⟩
  have h := (pr.2.2.2 a same).2.2.1
  obtain ⟨b,hb,e,ag⟩ := RudolphClassical6Germ.straight _ _ h
  exact ⟨b,hb,fun z hz => (e hz).trans (c z hz),ag⟩

end Frontier.RudolphClassical6Orientation
end
