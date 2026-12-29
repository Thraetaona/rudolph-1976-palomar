module

public import Frontier.RudolphHandle4Radial.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Radial

open Complex
variable {p q : ℕ}

theorem pos (p q : ℕ) (s : I) (x : Circle) : 0 ≤ (line p q s x).re := by
  have e : ‖(x:ℂ)^q‖ = 1 := by rw [norm_pow,Circle.norm_coe,one_pow]
  have h : -1 ≤ ((x:ℂ)^q).re := (abs_le.mp ((abs_re_le_norm _).trans e.le)).1
  rw [line,add_re,re_ofReal_mul,re_ofReal_mul,add_re,one_re,
    show ((4:ℂ)^p).re = (4:ℝ)^p by exact_mod_cast (ofReal_re ((4:ℝ)^p))]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) (by linarith))
    (mul_nonneg s.property.1 (by positivity))

theorem continuousRay (hp : 0 < p) (q : ℕ) :
    Continuous (fun y : I × Circle => ray p q y.1 y.2) := by
  have re : 0 < ((p:ℂ)⁻¹).re := by rw [← ofReal_natCast,← ofReal_inv,ofReal_re]; positivity
  refine Continuous.prodMk continuous_snd ?_
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (continuousAt_cpow_const_of_re_pos (.inl (pos p q y.1 y.2)) re).comp (f := fun z : I × Circle => line p q z.1 z.2) (x := y)
    (show Continuous (fun z : I × Circle => line p q z.1 z.2) by unfold line; fun_prop).continuousAt

theorem guard : Guard_Stmt := by
  intro p q hp s x
  let w := (ray p q s x).2
  have wp : w^p = line p q s x := cpow_nat_inv_pow _ (by omega)
  have big : 16 ≤ (4:ℝ)^p := by
    exact (show (16:ℝ) ≤ 4^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hp)
  have lo := s.property.1
  have hi := s.property.2
  have e : ‖(x:ℂ)^q‖ = 1 := by rw [norm_pow,Circle.norm_coe,one_pow]
  have hx := (re_le_norm _).trans e.le
  have eq : line p q s x =
      ((1-(s:ℝ)+(s:ℝ)*(4:ℝ)^p:ℝ):ℂ) + ((1-(s:ℝ):ℝ):ℂ)*(x:ℂ)^q := by
    unfold line
    push_cast
    ring
  have realPart : (line p q s x).re = 1-s+s*(4:ℝ)^p + (1-(s:ℝ))*((x:ℂ)^q).re := by
    rw [eq,add_re,ofReal_re,re_ofReal_mul]
  have uw : ‖line p q s x‖ ≤ 1-s+s*(4:ℝ)^p + (1-(s:ℝ)) := by
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,e,mul_one,norm_real,norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hi),Real.norm_of_nonneg
        (add_nonneg (sub_nonneg.mpr hi) (mul_nonneg lo (by positivity)))]
  constructor
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4) (by omega : p ≠ 0)).mp
    rw [← norm_pow,wp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ (4:ℝ)^p-2 by linarith)]
  change 1 ≤ (w^p - (cutoff w:ℂ) * (x:ℂ)^q).re
  rw [wp,sub_re,re_ofReal_mul,realPart]
  by_cases small : ‖w‖ ≤ 2
  · rw [cutoff_one small]
    nlinarith
  have nw : 4 ≤ ‖line p q s x‖ := by
    rw [← wp,norm_pow]
    refine (show (4:ℝ) ≤ ‖w‖^2 by nlinarith).trans (pow_le_pow_right₀ (by linarith) hp)
  have bx := (abs_le.mp ((abs_re_le_norm _).trans e.le)).1
  have cut : cutoff w ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have non : 0 ≤ cutoff w := le_max_left _ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1+((x:ℂ)^q).re by linarith),
    mul_le_mul_of_nonneg_left hx non]

theorem fix (p q : ℕ) (z : Point) (a : ℝ) (ha : 0 ≤ a) (hz : value p q z = ↑a) :
    spin p q (-(value p q z).arg/(2*Real.pi)) z = z := by
  simp [spin,hz,arg_ofReal_of_nonneg ha,cis_zero]

theorem slide : Slide_Stmt := by
  intro p q hp hq
  have pp : 0 < p := by omega
  let r (z : I × Circle) := ray p q z.1 z.2
  let g (z) := value p q (r z)
  have right (z) : 1 ≤ (g z).re := (guard hp z.1 z.2).2
  have norm (z) : 1 ≤ ‖g z‖ := (right z).trans (re_le_norm _)
  have cg : Continuous g := (cont_value p q).comp (continuousRay pp q)
  have ca : Continuous (fun z => (g z).arg) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (continuousAt_arg (mem_slitPlane_iff.mpr
      (.inl (lt_of_lt_of_le zero_lt_one (right z))))).comp cg.continuousAt
  let t (z) := -(g z).arg/(2*Real.pi)
  let F (z) := spin p q (t z) (r z)
  have cf : Continuous F := by
    have cr : Continuous r := continuousRay pp q
    have ct : Continuous t := ca.neg.div_const _
    exact ((cis.continuous.comp (ct.div_const _)).mul cr.fst).prodMk
      ((show Continuous (fun z => (cis (t z/p):ℂ)) by fun_prop).mul cr.snd)
  have val (z) : value p q (F z) = ↑‖g z‖ := by
    rw [show F z = _ from rfl,spin_value pp hq]
    have e : (cis (t z):ℂ) = (exp ((g z).arg * Complex.I))⁻¹ := by
      change (Circle.exp (-(g z).arg/(2*Real.pi)*(2*Real.pi)):ℂ) = _
      rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0),Circle.coe_exp,ofReal_neg,
        neg_mul,exp_neg]
    change (cis (t z):ℂ) * g z = _
    rw [e,mul_comm,← div_eq_mul_inv,div_eq_iff (exp_ne_zero _),norm_mul_exp_arg_mul_I]
  have ng (z) : ‖value p q (F z)‖ = ‖g z‖ := by rw [val,norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have mem (z) : F z ∈ shell p q := by
    refine ⟨?_,show 1/4 ≤ ‖value p q (F z)‖ by rw [ng]; linarith [norm z]⟩
    change ‖(spin p q (t z) (r z)).2‖ ≤ 4
    rw [spin_norm]
    exact (guard hp _ _).1
  refine ⟨⟨fun z => ⟨F z,mem z⟩,cf.subtype_mk _⟩,?_,?_,?_⟩
  · intro x
    change F (0,x) = _
    have at0 : r (0,x) = rootSection p q x := by simp [r,ray,line,rootSection]
    let w := (rootSection p q x).2
    have wp : w^p = 1+(x:ℂ)^q := cpow_nat_inv_pow _ pp.ne'
    have bound : ‖w‖ ≤ 2 := by
      have a := norm_add_le (1:ℂ) ((x:ℂ)^q)
      rw [← wp,norm_pow,norm_one,norm_pow,Circle.norm_coe,one_pow] at a
      by_contra! bad
      linarith [le_self_pow₀ (show 1 ≤ ‖w‖ by linarith) pp.ne']
    have ok : value p q (r (0,x)) = ↑(1:ℝ) := by
      rw [at0]
      change w^p - (cutoff w : ℂ)*(x:ℂ)^q = _
      rw [wp,cutoff_one bound,ofReal_one,one_mul,add_sub_cancel_right]
    exact (fix p q _ 1 zero_le_one ok).trans at0
  · intro x
    have at1 : r (1,x) = (x,4) := by
      have eq : ((4:ℂ)^p)^((p:ℂ)⁻¹) = 4 := by
        have h := congrArg Complex.ofReal (Real.pow_rpow_inv_natCast (by norm_num : (0:ℝ) ≤ 4) pp.ne')
        rw [ofReal_cpow (by positivity),ofReal_inv,ofReal_natCast,ofReal_pow,ofReal_ofNat] at h
        exact h
      simp [r,ray,line,eq]
    have ok : value p q (r (1,x)) = ↑((4:ℝ)^p) := by
      rw [at1,value,cutoff_zero (by norm_num)]
      simp
    exact (fix p q _ _ (by positivity) ok).trans at1
  intro z
  change direction (value p q (F z)) = 1 ∧ 1 ≤ ‖value p q (F z)‖
  rw [ng,val]
  have pos := lt_of_lt_of_le zero_lt_one (norm z)
  refine ⟨Circle.ext ?_,norm z⟩
  rw [direction_val (ofReal_ne_zero.mpr pos.ne'),norm_real,Real.norm_of_nonneg pos.le,
    div_self (ofReal_ne_zero.mpr pos.ne'),Circle.coe_one]

end Frontier.RudolphHandle4Radial
end
