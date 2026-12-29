module

public import Frontier.RudolphSafe9.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Set Complex Frontier.RudolphConnector9 Frontier.RudolphSplice5Clip
namespace Frontier.RudolphSafe9

theorem pos (t : ℝ) : 0 < scale t := by
  unfold scale
  have : fade t ≤ 1 := min_le_left _ _
  linarith

theorem length {s : ℝ} (hs : s^2 = 1) : ‖pole s‖ = 1/2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num),Complex.sq_norm]
  simp only [pole,Complex.normSq_apply]
  nlinarith

theorem nest {s u t : ℝ} (hs : s^2 = 1) (lt : u < t) :
    ‖fade u • pole s - fade t • pole s‖ + scale u*u < scale t*t := by
  have d : 0 ≤ fade u - fade t :=
    sub_nonneg.mpr (min_le_min le_rfl (by linarith))
  rw [← sub_smul,norm_smul,length hs,Real.norm_of_nonneg d]
  by_cases h : t ≤ 3/4
  · have e : fade u = 1 := min_eq_left (by linarith)
    have f : fade t = 1 := min_eq_left (by linarith)
    unfold scale
    rw [e,f]
    linarith
  have a := mul_pos (pos u) (sub_pos.mpr lt)
  have b := mul_nonneg d (show 0 ≤ 7/8*t-1/2 by linarith)
  unfold scale at *
  nlinarith only [a,b]

theorem level (s : ℝ) (z : ℂ) :
    ‖shift s z - fade ‖z‖ • pole s‖ = scale ‖z‖ * ‖z‖ := by
  rw [shift,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (pos _).le]

theorem strict {s : ℝ} (hs : s^2 = 1) {x : ℂ} {t : ℝ} (h : ‖x‖ < t) :
    ‖shift s x - fade t • pole s‖ < scale t*t := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fade ‖x‖ • pole s) _).trans_lt ?_
  rw [level,add_comm]
  exact nest hs h

theorem move : Move_Stmt := by
  intro s hs
  have fc : Continuous fade := by unfold fade; fun_prop
  have sc : Continuous scale := by unfold scale; fun_prop
  have ff : fade 1 = 0 := by norm_num [fade]
  have sf : scale 1 = 1 := by norm_num [scale,ff]
  refine ⟨by unfold shift; fun_prop,?_,?_,?_,?_⟩
  · intro x y e
    rcases lt_trichotomy ‖x‖ ‖y‖ with h|h|h
    · have a := strict hs h
      rw [e,level] at a
      exact False.elim (lt_irrefl _ a)
    · unfold shift at e
      rw [h] at e
      exact smul_right_injective _ (pos _).ne' (add_left_cancel e)
    have a := strict hs h
    rw [← e,level] at a
    exact False.elim (lt_irrefl _ a)
  · intro z
    rcases lt_trichotomy ‖z‖ 1 with h|h|h
    · have a := strict hs h
      rw [ff,zero_smul,sub_zero,sf,one_mul] at a
      exact iff_of_true a.le h.le
    · simp [shift,h,ff,sf]
    have a := nest hs h
    rw [ff,zero_smul,sf,one_mul] at a
    have b := norm_sub_le_norm_sub_add_norm_sub (shift s z) (0:ℂ) (fade ‖z‖ • pole s)
    rw [level,sub_zero] at b
    exact iff_of_false (by linarith) (not_le.mpr h)
  · intro z hz
    let g : ℝ → ℝ := fun t => scale t*t - ‖z - fade t • pole s‖
    have hg : Continuous g := by unfold g; fun_prop
    have lo : g 0 ≤ 0 := by simp [g]
    have hi : 0 ≤ g 1 := by simpa [g,ff,sf] using sub_nonneg.mpr hz
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one hg.continuousOn ⟨lo,hi⟩
    have ee : ‖z - fade t • pole s‖ = scale t*t := (sub_eq_zero.mp eq).symm
    let x := (scale t)⁻¹ • (z - fade t • pole s)
    have ex : ‖x‖ = t := by
      unfold x
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pos t)).le,ee,
        inv_mul_cancel_left₀ (pos t).ne']
    refine ⟨x,ex.le.trans ht.2,?_⟩
    rw [shift,ex]
    unfold x
    rw [smul_inv_smul₀ (pos t).ne',add_sub_cancel]
  intro z hz
  simp [shift,hz,ff,sf]

theorem guard : Guard_Stmt := by
  intro s r hs hr lt c clip P _ m l b f H
  obtain ⟨ct,inj,mem,sur,fix⟩ := move hs
  constructor
  · refine ⟨inj.comp H.inj,fun x => (mem _).mpr (H.mem x),?_,ct.comp H.cont,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,hz⟩ := sur z hz
      obtain ⟨u,rfl⟩ := H.onto x hx
      exact ⟨u,hz⟩
    · intro z
      rw [Function.comp_apply,H.edge,fix _ (Circle.norm_coe _)]
    intro j
    obtain ⟨v,hv,hb⟩ := H.fill j
    exact ⟨⟨_,ct.comp v.continuous⟩,fun z => congrArg (shift s) (hv z),fun z => congrArg (shift s) (hb z)⟩
  intro x hx R y
  have hR : 2/3 < R := by
    have : R^2 = 1-r^2 := Real.sq_sqrt (by nlinarith)
    nlinarith [show 0 ≤ R from Real.sqrt_nonneg _]
  have f₀ : fade ‖f x‖ = 1 := min_eq_left (by linarith)
  have eq : (shift s ∘ f) x = pole s + (1/8 : ℝ) • f x := by
    norm_num [shift,scale,f₀]
  have him : 3/8 ≤ s * ((shift s ∘ f) x).im := by
    rw [eq,add_im,Complex.smul_im,smul_eq_mul]
    have hi : |(f x).im| ≤ 3/4 := (Complex.abs_im_le_norm (f x)).trans hx
    change 3/8 ≤ s * (s/2 + 1/8 * (f x).im)
    rcases sq_eq_one_iff.mp hs with h|h <;> rw [h] <;> linarith [abs_le.mp hi]
  have hh : 1/4 ≤ s * (R • (shift s ∘ f) x).im := by
    rw [Complex.smul_im,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left him (show 0 ≤ R by linarith)]
  have ee : y = pole s + (1/8 : ℝ) • f x := by
    unfold y
    rw [clip.fixed _ hh,inv_smul_smul₀ (by linarith : R ≠ 0)]
    exact eq
  refine ⟨ee,?_⟩
  rw [ee]
  apply (norm_add_le _ _).trans
  rw [length hs,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)]
  linarith

end Frontier.RudolphSafe9
end
