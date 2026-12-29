module

public import Frontier.RudolphClassical7Dome.Statements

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Corner Frontier.RudolphClassical7Triple Frontier.RudolphClassical7Mirror
namespace Frontier.RudolphClassical7Dome

theorem roof_pos {s} (h : 0 < roof s) : 0 < 1-s^2 := Real.sqrt_pos.mp h

theorem topcircle {s} (h : 0 < roof s) : top s ∈ circle1 := by
  have a : normSq (top s) = 1 := by
    rw [normSq_apply]
    change s*s + roof s * roof s = 1
    have q : roof s ^ 2 = 1 - s^2 := Real.sq_sqrt (roof_pos h).le
    nlinarith
  rw [normSq_eq_norm_sq] at a
  change ‖top s‖ = 1
  nlinarith [norm_nonneg (top s)]

theorem speed {k} (U : Upper k) {s} (h : 0 < roof s) :
    0 < heightK k s := div_pos (U.2.1 _ (topcircle h) h) h

theorem projection : Top_Stmt := by
  intro k U z p
  have T := topcircle p
  have l := U.2.1 _ T p
  let x := k (top z.re)
  have e : x.1.re^2 + x.1.im^2 + normSq x.2 = 1 := by
    rw [pow_two,pow_two]
    exact U.1.round T
  have D : delta (spanDisk k z) = x.1.im^2 := by
    rw [spanDisk,ite_eq_left p]
    change 1 - x.1.re^2 - normSq x.2 = _
    linarith
  refine ⟨?_,D.symm ▸ sq_pos_of_pos l,?_⟩
  · rw [project,D,Real.sqrt_sq l.le,spanDisk,ite_eq_left p]
    rfl
  rw [spanDisk,ite_eq_left p,← normSq_eq_norm_sq,normSq_apply]
  change x.1.re*x.1.re+(z.im*heightK k z.re)*(z.im*heightK k z.re)+normSq x.2 = _
  have sq : roof z.re^2 = 1-z.re^2 := Real.sq_sqrt (roof_pos p).le
  have a : (heightK k z.re)^2 * roof z.re^2 = x.1.im^2 := by
    rw [← mul_pow,heightK,div_mul_cancel₀ _ p.ne']
  rw [sq] at a
  linear_combination e + a

theorem roofC : Continuous roof := by unfold roof; fun_prop

theorem mkSmooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f g : X → ℝ} (a : ContDiffAt ℝ ∞ f x) (b : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => (⟨f y,g y⟩ : ℂ)) x := by
  have e : (fun y => (⟨f y,g y⟩ : ℂ)) = fun y => (f y : ℂ) + g y*I := by
    funext y; apply Complex.ext <;> simp
  rw [e]
  exact (ofRealCLM.contDiff.contDiffAt.comp x a).add
    ((ofRealCLM.contDiff.contDiffAt.comp x b).mul contDiffAt_const)

theorem rise {k} (U : Upper k) {z : ℂ} (p : 0 < roof z.re) :
    ContDiffAt ℝ ∞ (spanDisk k) z := by
  have dr : ContDiffAt ℝ ∞ (fun x : ℂ => roof x.re) z :=
    (contDiffAt_const.sub (reCLM.contDiff.contDiffAt.pow 2)).sqrt (roof_pos p).ne'
  have d : ContDiffAt ℝ ∞ (fun x : ℂ => top x.re) z :=
    mkSmooth reCLM.contDiff.contDiffAt dr
  have c : ContDiffAt ℝ ∞ (fun x : ℂ => k (top x.re)) z :=
    (ksmooth U.1 (topcircle p)).comp_of_eq z d (mapsTo_univ _ _) rfl
  have R : ContDiffAt ℝ ∞ (raw k) z :=
    (mkSmooth (reCLM.contDiff.contDiffAt.comp z c.fst)
      (imCLM.contDiff.contDiffAt.mul ((imCLM.contDiff.contDiffAt.comp z c.fst).div dr p.ne'))).prodMk c.snd
  apply R.congr_of_eventuallyEq
  filter_upwards [dr.continuousAt.eventually (lt_mem_nhds p)] with x hx
  exact ite_eq_left hx

theorem back : Back_Stmt := by
  intro k U r sr e z p
  constructor
  · filter_upwards [(roofC.comp continuous_re).continuousAt.eventually (lt_mem_nhds p)] with x hx
    change 0 < roof x.re at hx
    refine ⟨rise U hx,?_⟩
    rw [decode,(projection U x hx).1,e _ (topcircle hx),spanDisk,ite_eq_left hx]
    have q := (U.2.1 _ (topcircle hx) hx).ne'
    apply Complex.ext
    · rfl
    change x.im * ((k (top x.re)).1.im / roof x.re) * roof x.re / (k (top x.re)).1.im = x.im
    field_simp
  let y := spanDisk k z
  have a : ContDiffAt ℝ ∞ (fun p : E => p.1.re) y := reCLM.contDiff.contDiffAt.comp y contDiffAt_fst
  have m : ContDiffAt ℝ ∞ delta y := (contDiffAt_const.sub (a.pow 2)).sub
    (nsmooth.contDiffAt.comp y contDiffAt_snd)
  have l : 0 < delta y := (projection U z p).2.1
  have d : ContDiffAt ℝ ∞ project y :=
    (mkSmooth a (m.sqrt l.ne')).prodMk contDiffAt_snd
  have c := sr.contDiffAt.comp y d
  have j : (project y).1.im ≠ 0 := (Real.sqrt_pos.mpr l).ne'
  exact mkSmooth (reCLM.contDiff.contDiffAt.comp y c)
    (((imCLM.contDiff.contDiffAt.comp y contDiffAt_fst).mul
      (imCLM.contDiff.contDiffAt.comp y c)).div
        (imCLM.contDiff.contDiffAt.comp y d.fst) j)

theorem ends : End_Stmt := by
  rintro k ⟨_,_,r,rp,e⟩ z h
  have q : roof z.re < r := h.symm ▸ rp
  filter_upwards [(roofC.comp continuous_re).continuousAt.eventually (gt_mem_nhds q)] with x hx
  rw [spanDisk]
  split
  · next p =>
    have g := e _ (topcircle p) hx
    rw [raw,heightK,g]
    have u : (standard (top x.re)).1.im = roof x.re := rfl
    rw [u,div_self p.ne',mul_one]
    rfl
  rfl

end Frontier.RudolphClassical7Dome
end

