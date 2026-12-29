module

public import Frontier.RudolphConnector9M.Statements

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


open scoped OnePoint
open Frontier.RudolphCapPage

theorem pole : Pole_Stmt := by
  have z : poleAt 0 = (OnePoint.infty : OnePoint ℂ) := by simp [poleAt]
  have val (x : ℂ) (h : x ≠ 0) : poleAt x = (↑x⁻¹ : OnePoint ℂ) := by simp [poleAt,h]
  refine ⟨?_,?_,z,val⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases e : x = 0
    · subst x
      rw [continuousAt_iff_punctured_nhds,z]
      have t : Tendsto (fun x : ℂ => (x : OnePoint ℂ)) (Bornology.cobounded ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
        rw [Metric.cobounded_eq_cocompact,← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      apply (t.comp tendsto_inv₀_nhdsNE_zero).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (val x hx).symm
    have g : ContinuousAt (fun x : ℂ => (↑x⁻¹ : OnePoint ℂ)) x :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_id.inv₀ e)
    apply g.congr
    filter_upwards [isOpen_ne_fun continuous_id continuous_const |>.mem_nhds e] with y hy
    exact (val y hy).symm
  intro x y e
  by_cases a : x = 0 <;> by_cases b : y = 0
  · exact a.trans b.symm
  · rw [a,z,val y b] at e
    exact (OnePoint.infty_ne_coe _ e).elim
  · rw [b,z,val x a] at e
    exact (OnePoint.coe_ne_infty _ e).elim
  rw [val x a,val y b,OnePoint.coe_eq_coe] at e
  exact inv_injective e

theorem outsideChart : Outside_Stmt := by
  intro b
  obtain ⟨cont,inj,z,val⟩ := pole
  have mi : Function.Involutive (mirror b) := by intro x; cases b <;> simp [mirror]
  have mn (x) : ‖mirror b x‖ = ‖x‖ := by cases b <;> simp [mirror]
  have mc : Continuous (mirror b) := by
    cases b
    · exact Complex.conjCLE.continuous
    exact continuous_id
  let V : C(↥disk2,OnePoint ℂ) := ⟨_,cont.comp (mc.comp continuous_subtype_val)⟩
  have v (x) : V x = poleAt (mirror b x.val) := rfl
  refine ⟨V,fun _ _ e => Subtype.ext (mi.injective (inj e)),v,?_,?_⟩
  · intro x
    have h : mirror b x ≠ 0 := norm_ne_zero_iff.mp (by rw [mn,Circle.norm_coe]; norm_num)
    change poleAt (mirror b x) = _
    rw [val _ h,OnePoint.coe_eq_coe]
    cases b
    · change (conj (x:ℂ))⁻¹ = x
      rw [← Circle.coe_inv_eq_conj,Circle.coe_inv,inv_inv]
    rfl
  intro y
  constructor
  · rintro ⟨x,rfl⟩ ⟨a,ha,eq⟩
    change (a : OnePoint ℂ) = poleAt (mirror b x.val) at eq
    by_cases t : mirror b x.val = 0
    · rw [t,z] at eq
      exact OnePoint.coe_ne_infty _ eq
    rw [val _ t,OnePoint.coe_eq_coe] at eq
    rw [eq,norm_inv] at ha
    have pos := norm_pos_iff.mpr t
    rw [inv_le_one₀ pos,mn] at ha
    exact x.property.not_ge ha
  intro no
  cases y with
  | infty =>
    refine ⟨⟨0,by simp⟩,?_⟩
    change poleAt (mirror b 0) = (OnePoint.infty : OnePoint ℂ)
    simpa [mirror] using z
  | coe y =>
    have hy : 1 < ‖y‖ := lt_of_not_ge fun h => no ⟨y,h,rfl⟩
    have yp : 0 < ‖y‖ := by linarith
    have small : ‖mirror b y⁻¹‖ < 1 := by rw [mn,norm_inv,inv_lt_one₀ yp]; exact hy
    refine ⟨⟨_,small⟩,?_⟩
    change poleAt (mirror b (mirror b y⁻¹)) = _
    rw [mi _,val _ (inv_ne_zero (norm_pos_iff.mp yp)),inv_inv]

theorem interpolate : Interpolate_Stmt := by
  classical
  intro m u hi v
  let B (j : Fin m) (t : ℝ) := ∏ i ∈ Finset.univ.erase j, (t-u i)/(u j-u i)
  have own (j) : B j (u j) = 1 := by
    apply Finset.prod_eq_one
    intro i hi'
    exact div_self (sub_ne_zero.mpr (hi.ne (Finset.mem_erase.mp hi').1.symm))
  have off (i j) (hne : i ≠ j) : B j (u i) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩)
    simp
  refine ⟨⟨fun t => ∑ j, B j t * v j,by unfold B; fun_prop⟩,?_⟩
  intro i
  change ∑ j, B j (u i) * v j = v i
  rw [Finset.sum_eq_single i,own,one_mul]
  · intro j _ h
    rw [off i j h.symm,zero_mul]
  simp

def horizontal (f : C(ℝ,ℝ)) : ℂ ≃ₜ ℂ where
  toFun z := z + (f z.im : ℂ)
  invFun z := z - (f z.im : ℂ)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def vertical (f : C(ℝ,ℝ)) : ℂ ≃ₜ ℂ where
  toFun z := z + (f z.re : ℂ)*Complex.I
  invFun z := z - (f z.re : ℂ)*Complex.I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem separate {m : ℕ} {x : Fin m → ℂ} (hx : Function.Injective x) :
    ∃ h : ℂ ≃ₜ ℂ, Function.Injective (fun j => (h (x j)).re) := by
  let bad := fun p : Fin m × Fin m =>
    ((x p.2).re - (x p.1).re) / ((x p.1).im - (x p.2).im)
  obtain ⟨d,hd⟩ := Infinite.exists_notMem_finset (Finset.univ.image bad)
  let f : C(ℝ,ℝ) := ⟨fun y => d*y,by fun_prop⟩
  refine ⟨horizontal f,?_⟩
  intro i j e
  change (x i + (f (x i).im:ℂ)).re = (x j + (f (x j).im:ℂ)).re at e
  simp only [add_re,ofReal_re,f,ContinuousMap.coe_mk] at e
  by_cases g : (x i).im = (x j).im
  · rw [g] at e
    exact hx (Complex.ext (add_right_cancel e) g)
  apply False.elim
  apply hd
  refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,?_⟩
  change ((x j).re-(x i).re)/((x i).im-(x j).im) = d
  rw [div_eq_iff (sub_ne_zero.mpr g)]
  linarith

theorem straighten {m : ℕ} {x : Fin m → ℂ} (hx : Function.Injective x) :
    ∃ h : ℂ ≃ₜ ℂ, ∀ j, h (x j) = ((j.val : ℝ) : ℂ) := by
  obtain ⟨h,hh⟩ := separate hx
  obtain ⟨f,hf⟩ := interpolate hh (fun j => (j.val:ℝ)-(h (x j)).im)
  let y := fun j => vertical f (h (x j))
  have imy (j) : (y j).im = j.val := by
    change (h (x j) + (f (h (x j)).re:ℂ)*Complex.I).im = _
    simp [hf]
  have inj : Function.Injective (fun j => (y j).im) := by
    intro i j e
    change (y i).im = (y j).im at e
    rw [imy,imy] at e
    exact Fin.ext (Nat.cast_injective e)
  obtain ⟨g,hg⟩ := interpolate inj (fun j => (j.val:ℝ)-(y j).re)
  let z := fun j => horizontal g (y j)
  have imz (j) : (z j).im = j.val := by
    change (y j + (g (y j).im:ℂ)).im = _
    simp [imy]
  have rez (j) : (z j).re = j.val := by
    change (y j + (g (y j).im:ℂ)).re = _
    rw [add_re,ofReal_re,hg]
    ring
  let k : C(ℝ,ℝ) := ⟨Neg.neg,continuous_neg⟩
  refine ⟨((h.trans (vertical f)).trans (horizontal g)).trans (vertical k),fun j => ?_⟩
  change z j + ((-(z j).re:ℝ):ℂ)*Complex.I = _
  apply Complex.ext <;> simp [rez,imz]

theorem placePoints : PlacePoints_Stmt := by
  intro m x y i j
  obtain ⟨h,hx⟩ := straighten i
  obtain ⟨g,gy⟩ := straighten j
  exact ⟨h.trans g.symm,fun k => g.symm_apply_eq.mpr ((hx k).trans (gy k).symm)⟩

end Frontier.RudolphConnector9
end
