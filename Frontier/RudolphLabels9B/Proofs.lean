module

public import Frontier.RudolphLabels9B.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Set Topology Filter
open scoped Classical OnePoint unitInterval
open Frontier.RudolphPhase Frontier.RudolphPatternChart Frontier.RudolphSingular
  Frontier.RudolphTiles8Sphere Frontier.RudolphTiles8Lift Frontier.RudolphTiles8Pair
  Frontier.RudolphStar8 Frontier.RudolphFold8 Frontier.RudolphMesh8 Frontier.RudolphBridge8
  Frontier.RudolphCount8 Frontier.RudolphCaps5Glue
namespace Frontier.RudolphLabels9

theorem apart {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    {s : Set ℝ} (hs : IsPreconnected s) (non : ∀ t ∈ s, f t = g t → False)
    (ng : ∀ t, 0 ≤ g t) {x : ℝ} (hx : x ∈ s) (fx : 0 < f x - g x)
    {y : ℝ} (hy : y ∈ s) : 0 < f y := by
  by_contra! h
  obtain ⟨t,ht,e⟩ := hs.intermediate_value hy hx (cf.sub cg).continuousOn
    (show (0:ℝ) ∈ Icc (f y - g y) (f x - g x) from
      ⟨sub_nonpos.mpr (h.trans (ng y)),fx.le⟩)
  exact non t ht (sub_eq_zero.mp e)

variable {d e : Tri R} {h : C(R,Δ2)}

theorem realPositive (H : Atlas d e h) (t : ℝ) : ((t:ℂ):R) = d (axis h t) :=
  H.above _ (by simp)

theorem axes : Axes_Stmt := by
  intro d e h H
  let x (t) := X (axis h t)
  let y (t) := Y (axis h t)
  have cx : Continuous x := by unfold x X axis; fun_prop
  have cy : Continuous y := by unfold y Y axis; fun_prop
  have x0 : x 0 = 0 := by simp [x,X,axis,H.zero,zeroV]
  have x1 : x 1 = 1 := by simp [x,X,axis,H.one,oneV]
  have y0 : y 0 = 0 := by simp [y,Y,axis,H.zero,zeroV]
  have y1 : y 1 = 0 := by simp [y,Y,axis,H.one,oneV]
  have inj : Function.Injective (axis h) := by
    intro a b he
    exact Complex.ofReal_injective (OnePoint.coe_injective
      ((realPositive H a).trans ((congrArg d he).trans (realPositive H b).symm)))
  have notPole (t) : x t = 1 → x t = y t → False := by
    intro a b
    have eq : axis h t = infV := deltaExt a (b.symm.trans a)
    have ed : (∞:R) = d infV := by
      rcases H.fold.2.2.1 ∞ with g|g
      · rwa [H.pole] at g
      rw [H.pole] at g
      have eqt := realPositive H t
      rw [eq] at eqt
      have he := H.below (t:ℂ) (by simp)
      change ((t:ℂ):R) = e (axis h t) at he
      rw [eq,← g] at he
      exact (OnePoint.coe_ne_infty _ he).elim
    exact OnePoint.coe_ne_infty _ ((realPositive H t).trans ((congrArg d eq).trans ed.symm))
  have side (t) : y t = 0 ∨ x t = 1 ∨ x t = y t :=
    H.fold.2.2.2 _ ((realPositive H t).symm.trans (H.below (t:ℂ) (by simp)))
  have u (t) : x t ≤ 1 := (axis h t).val.1.property.2
  have n (t) : 0 ≤ y t := (axis h t).val.2.property.1
  have v (t) : y t ≤ x t := (axis h t).property
  have lo {t : ℝ} (ht : t < 1) : x t < 1 := by
    apply sub_pos.mp
    apply apart (f := fun t => 1 - x t) (g := fun t => (x t - y t) * y t)
      (continuous_const.sub cx) ((cx.sub cy).mul cy) isPreconnected_Iio _
      (fun t => mul_nonneg (sub_nonneg.mpr (v t)) (n t))
      (show (0:ℝ) ∈ Iio 1 by simp) (by simp [x0,y0]) ht
    intro z hz ez
    have a : x z = 1 := by
      rcases side z with eq|eq|eq
      · rw [eq,mul_zero] at ez; linarith
      · exact eq
      rw [eq,sub_self,zero_mul] at ez; linarith
    rw [a,sub_self] at ez
    rcases mul_eq_zero.mp ez.symm with b|b
    · exact notPole z a (by linarith)
    have g := inj (deltaExt (a.trans x1.symm) (b.trans y1.symm))
    exact ne_of_lt hz g
  have hi {t : ℝ} (ht : 0 < t) : y t < x t := by
    apply sub_pos.mp
    apply apart (f := fun t => x t - y t) (g := fun t => (1 - x t) * y t)
      (cx.sub cy) ((continuous_const.sub cx).mul cy) isPreconnected_Ioi _
      (fun t => mul_nonneg (sub_nonneg.mpr (u t)) (n t))
      (show (1:ℝ) ∈ Ioi 0 by simp) (by simp [x1,y1]) ht
    intro z hz ez
    have a : x z = y z := by
      rcases side z with eq|eq|eq
      · rw [eq,mul_zero] at ez; linarith
      · rw [eq,sub_self,zero_mul] at ez;linarith
      exact eq
    rw [a,sub_self] at ez
    rcases mul_eq_zero.mp ez.symm with b|b
    · exact notPole z (by linarith) a
    have g := inj (deltaExt ((a.trans b).trans x0.symm) (b.trans y0.symm))
    exact ne_of_gt hz g
  have mid (t) (l : 0 ≤ t) (r : t ≤ 1) : y t = 0 := by
    rcases l.eq_or_lt with g|g
    · rw [← g]; exact y0
    rcases r.eq_or_lt with f|f
    · rw [f];exact y1
    exact (side t).resolve_right (not_or.mpr ⟨(lo f).ne,(hi g).ne'⟩)
  have inside (t) (a : y t = 0) : 0 ≤ t ∧ t ≤ 1 := by
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) cx.continuousOn
      (show x t ∈ Icc (x 0) (x 1) by rw [x0,x1];exact ⟨(n t).trans (v t),u t⟩)
    rwa [inj (deltaExt eq ((mid s hs.1 hs.2).trans a.symm))] at hs
  intro t
  refine ⟨mid t,?_,?_⟩
  · intro ht
    rcases side t with g|g|g
    · change x t = 1; rw [le_antisymm (inside t g).2 ht,x1]
    · exact g
    exact ((hi (zero_lt_one.trans_le ht)).ne' g).elim
  intro ht
  rcases side t with g|g|g
  · change x t = y t; rw [le_antisymm ht (inside t g).1,x0,y0]
  · exact ((lo (ht.trans_lt zero_lt_one)).ne g).elim
  exact g

end Frontier.RudolphLabels9
end
