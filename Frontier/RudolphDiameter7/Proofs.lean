module

public import Frontier.RudolphDiameter7.Statements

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
namespace Frontier.RudolphDiameter7

variable {Y : Type} [TopologicalSpace Y] {y : Y}

theorem halve (a : ∀ z, Path y z) (f : C(Circle,Y)) :
    valueAt a f = label a (chord (f.comp cis) 0 (1/2)) +
      label a (chord (f.comp cis) (1/2) 1) := by
  rw [addChord]
  apply congrArg (label a)
  apply ContinuousMap.ext
  intro t
  change f (Circle.exp (2*Real.pi*t)) = f (cis (0 + t.val*(1-0)))
  rw [zero_add,sub_zero,mul_one,mul_comm]
  rfl

theorem upper {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1/2) : 0 ≤ (cis x:ℂ).im := by
  change 0 ≤ (Circle.exp (x*(2*Real.pi)):ℂ).im
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem reflected (x : ℝ) : cis (1-x) = (cis x)⁻¹ := by
  rw [cis_sub,show cis 1 = 1 by simpa using Frontier.RudolphHandle4Bridge.cis_nat 1,one_div]

theorem lower {x : ℝ} (lo : 1/2 ≤ x) (hi : x ≤ 1) : (cis x:ℂ).im ≤ 0 := by
  have v := upper (x := 1-x) (by linarith) (by linarith)
  simpa only [reflected,Circle.coe_inv_eq_conj,conj_im,neg_nonneg] using v

theorem splitRims : Split_Stmt := by
  intro t r T U pt pr sm top bot S w l m n a b c Y _ f y d
  have axis {s : ℝ} {L : Chart} (win : Window s t r L) (z : Circle) (hz : (z:ℂ).im = 0) :
      ray L (z,w) r = leaf ((edgePoint r z).re:ℂ) w := by
    have e : (edgePoint r z).im = 0 := by simp [edgePoint,hz]
    have v := radial pr sm z w
    have h : s*(ray initial (z,w) r).1.im ≤ t := by
      rw [v]; change s*(edgePoint r z).im ≤ t; rw [e,mul_zero]; exact pt.le
    have same : edgePoint r z = ((edgePoint r z).re:ℂ) := Complex.ext rfl e
    exact (win _ (tip_norm (z,w) pr.le).le (Or.inl h)).trans
      (v.trans (congrArg (fun u => leaf u w) same))
  have left (z : Circle) (hz : 0 ≤ (z:ℂ).im) : n z = l z := by
    apply Subtype.ext
    rw [c,a,leveled,ite_eq_left (by simpa using hz)]
    exact ite_eq_left hz
  have right (z : Circle) (hz : (z:ℂ).im ≤ 0) : n z = m z := by
    apply Subtype.ext
    rw [c,b,leveled,ite_eq_left (by simpa using hz)]
    rcases hz.eq_or_lt with e|e
    · change (if 0 ≤ (z:ℂ).im then ray T (z,w) r else ray U (z,w) r) = _
      rw [ite_eq_left e.ge,axis top z e,axis bot z e]
    exact ite_eq_right e.not_ge
  have across (z : Circle) (hz : (z:ℂ).im ≤ 0) : l z = m z⁻¹ := by
    apply Subtype.ext
    rw [a,b,leveled,leveled]
    have diam : (edgePoint r z⁻¹).re = (edgePoint r z).re := by
      simp only [edgePoint,smul_re,Circle.coe_inv_eq_conj,conj_re]
    have inv : (z⁻¹:Circle).val.im = -(z:ℂ).im := by rw [Circle.coe_inv_eq_conj,conj_im]
    rw [diam]
    rcases hz.eq_or_lt with e|e
    · rw [ite_eq_left (by rw [e,mul_zero]),ite_eq_left (by rw [inv,e,neg_zero,mul_zero]),
        axis top z e,axis bot _ (by rw [inv,e,neg_zero]),diam]
    rw [ite_eq_right (by rw [one_mul]; exact e.not_ge),
      ite_eq_right (by rw [inv,neg_one_mul,neg_neg]; exact e.not_ge)]
  let L (q : C(Circle,↥S)) := (f.comp q).comp cis
  have A : chord (L n) 0 (1/2) = chord (L l) 0 (1/2) := by
    apply ContinuousMap.ext
    intro u
    exact congrArg f (left _ (upper (by linarith [u.property.1]) (by linarith [u.property.2])))
  have B : chord (L n) (1/2) 1 = chord (L m) (1/2) 1 := by
    apply ContinuousMap.ext
    intro u
    exact congrArg f (right _ (lower (by linarith [u.property.1]) (by linarith [u.property.2])))
  have D : chord (L l) (1/2) 1 = chord (L m) (1/2) 0 := by
    apply ContinuousMap.ext
    intro u
    let x := 1/2+u.val*(1-1/2)
    change f (l (cis x)) = f (m (cis (1/2+u.val*(0-1/2))))
    rw [across _ (lower (by dsimp [x]; linarith [u.property.1])
      (by dsimp [x]; linarith [u.property.2])),← reflected]
    congr 3
    dsimp [x]
    ring
  have zero : label d (chord (L m) (1/2) (1/2)) = 0 := add_left_cancel
    ((addChord d (L m) (1/2) (1/2) (1/2)).trans (add_zero _).symm)
  rw [halve,halve,halve]
  change label d (chord (L n) 0 (1/2)) + label d (chord (L n) (1/2) 1) =
    label d (chord (L l) 0 (1/2)) + label d (chord (L l) (1/2) 1) +
    (label d (chord (L m) 0 (1/2)) + label d (chord (L m) (1/2) 1))
  rw [A,B,D,add_assoc,← add_assoc (label d (chord (L m) (1/2) 0)),addChord,zero,zero_add]

theorem splice : Join_Stmt := by
  intro t η r T U F G pos lt sm tl tr wl wr hl hr S w inS l m n a b c Y _ f y d
  obtain ⟨l',ll,el⟩ := slide (by norm_num : (1:ℝ)^2 = 1) pos lt sm tl wl hl inS l a
  obtain ⟨m',mm,em⟩ := slide (by norm_num : (-1:ℝ)^2 = 1) pos lt sm tr wr hr inS m b
  exact ⟨_,_,relation d ((ContinuousMap.Homotopic.refl f).comp ll),
    relation d ((ContinuousMap.Homotopic.refl f).comp mm),
    splitRims (pos.trans lt) tl.pos sm wl wr el em c f d⟩

end Frontier.RudolphDiameter7
end
