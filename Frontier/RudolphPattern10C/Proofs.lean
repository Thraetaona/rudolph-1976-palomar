module

public import Frontier.RudolphPattern10C.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
  Frontier.RudolphTiles8 Frontier.RudolphTiles8Rims Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphBookSatellite Frontier.RudolphWide9
open scoped Classical ComplexConjugate

namespace Frontier.RudolphPattern10C
open Frontier.RudolphPattern10A
open Frontier.RudolphPattern10B Frontier.RudolphBookBasis Frontier.RudolphSmooth
open Frontier.RudolphCaps5Glue

theorem widthPos : 0 < width := Real.sqrt_pos.mpr (by norm_num)
theorem widthSq : width ^ 2 = 15/16 := Real.sq_sqrt (by norm_num)

theorem contStart (σ : Bool) : Continuous fun x : Circle × Disc => start σ x.1 x.2 := by
  have c : Continuous (view σ) := by cases σ <;> simp only [view,Bool.false_eq_true,↓reduceIte]
                                             <;> first | exact continuous_id | exact continuous_conj
  unfold start
  fun_prop

theorem distance (σ : Bool) (b : Circle) (z : Disc) :
    ‖(start σ b z).1‖ = width * ‖z.val‖ ∧
    ‖(start σ b z).2‖ = Real.sqrt (1 - (width * ‖z.val‖)^2) := by
  simp only [start,norm_mul,norm_real,Real.norm_of_nonneg widthPos.le,normView,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Circle.norm_coe,mul_one,and_self]

theorem inside (σ : Bool) (b : Circle) (z : Disc) :
    start σ b z ∈ outside initial (1/4) ∧ direction (start σ b z).2 = b ∧
      (‖(start σ b z).2‖ = 1/4 ↔ ‖z.val‖ = 1) := by
  have e := distance σ b z
  have k : (width * ‖z.val‖)^2 ≤ 15/16 := by
    rw [mul_pow,widthSq]
    nlinarith [z.property,norm_nonneg z.val]
  have f : ‖(start σ b z).2‖^2 = 1 - (width * ‖z.val‖)^2 := by
    rw [e.2,Real.sq_sqrt (by linarith)]
  have d : 1/4 ≤ ‖(start σ b z).2‖ := by nlinarith [norm_nonneg (start σ b z).2]
  refine ⟨?_,?_,?_⟩
  · rw [RudolphBookBasis.cover (by norm_num)]
    refine ⟨?_,d⟩
    change normSq (start σ b z).1 + normSq (start σ b z).2 = 1
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq,e.1,f,add_sub_cancel]
  · apply Circle.ext
    rw [direction_val (norm_pos_iff.mp (by linarith))]
    exact (congrArg (fun y : ℝ => (y:ℂ)*(b:ℂ) / (‖(start σ b z).2‖:ℂ)) e.2.symm).trans
      (mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr (by linarith)))
  rw [mul_pow,widthSq] at f
  constructor <;> intro H <;> nlinarith [norm_nonneg z.val]

theorem startEdge (σ : Bool) (b z : Circle) :
    start σ b (edge z) = initial (longitude σ z,(1/4:ℂ)*(b:ℂ)) := by
  have e : (1:ℝ) - 15/16 = (1/4:ℝ)^2 := by norm_num
  have d : 1 - ‖(1/4:ℂ)*(b:ℂ)‖^2 = 15/16 := by norm_num
  simp only [start,edge,initial,RudolphLongitude.chart,Circle.norm_coe,mul_one,widthSq,
    e,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/4),signed,normSq_eq_norm_sq,d,real_smul]
  rw [ofReal_div,ofReal_one,ofReal_ofNat]
  rfl

theorem reflect (σ : Bool) (z : ℂ) : view σ (view σ z) = z := by cases σ <;> simp [view]
theorem realView (σ : Bool) (r : ℝ) : view σ (r:ℂ) = (r:ℂ) := by cases σ <;> simp [view]

theorem initialDisks : Initial_Stmt := by
  intro σ
  refine ⟨?_,startEdge σ,inside σ⟩
  have data (x : ↥(outside initial (1/4))) :
      ‖x.val.1‖^2 + ‖x.val.2‖^2 = 1 ∧ 1/4 ≤ ‖x.val.2‖ := by
    have h := (Set.ext_iff.mp (RudolphBookBasis.cover (by norm_num : (1:ℝ)/4 < 1)) _).mp x.property
    rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq]
    exact h
  have bound (x : ↥(outside initial (1/4))) : ‖view σ x.val.1 / (width:ℂ)‖ ≤ 1 := by
    rw [norm_div,normView,norm_real,Real.norm_of_nonneg widthPos.le,div_le_iff₀ widthPos,one_mul]
    nlinarith [(data x).1,(data x).2,widthPos,widthSq]
  let f : Circle × Disc → ↥(outside initial (1/4)) :=
    fun x => ⟨_,(inside σ x.1 x.2).1⟩
  let g : ↥(outside initial (1/4)) → Circle × Disc :=
    fun x => (direction x.val.2,⟨_,bound x⟩)
  have l : Function.LeftInverse g f := by
    rintro ⟨b,z⟩
    refine Prod.ext (inside σ b z).2.1 (Subtype.ext ?_)
    change view σ ((width:ℂ)*view σ z.val) / (width:ℂ) = z.val
    rw [map_mul,realView,reflect,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr widthPos.ne')]
  have r : Function.RightInverse g f := by
    intro x
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change (width:ℂ) * view σ (view σ x.val.1/(width:ℂ)) = x.val.1
      rw [map_div₀,realView,reflect,mul_div_cancel₀ _ (ofReal_ne_zero.mpr widthPos.ne')]
    change (Real.sqrt (1 - (width * ‖view σ x.val.1/(width:ℂ)‖)^2):ℂ) *
      (direction x.val.2:ℂ) = x.val.2
    rw [norm_div,normView,norm_real,Real.norm_of_nonneg widthPos.le,mul_div_cancel₀ _ widthPos.ne',
      show 1 - ‖x.val.1‖^2 = ‖x.val.2‖^2 by linarith [(data x).1],
      Real.sqrt_sq (norm_nonneg _),radiusDir (norm_pos_iff.mp (by linarith [(data x).2]))]
  let _ := RudolphCaps5Glue.compact
  let e : Circle × Disc ≃ ↥(outside initial (1/4)) := ⟨f,g,l,r⟩
  have c : Continuous e := (contStart σ).subtype_mk _
  exact ⟨c.homeoOfEquivCompactToT2,fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem moves : Return_Stmt := by
  intro s ns hs p q hp hq σ b z
  refine ⟨(startEdge _ _ _).trans (scale ns hs _ _ _ _).symm,fun t w => ⟨?_,?_⟩⟩
  · have e : t / p * (p/q:ℝ) = t/q := by field_simp
    simp only [RudolphBookBasis.rotate,start,RudolphCaps5Glue.spin,farShift,norm_mul,
      Circle.norm_coe,one_mul,map_mul,viewed,e,Circle.coe_mul]
    exact Prod.ext (by ring) (by ring)
  exact ((motion hp hq (extent s) σ t b b z).2.2.2.2 w.val).2

end Frontier.RudolphPattern10C
end
