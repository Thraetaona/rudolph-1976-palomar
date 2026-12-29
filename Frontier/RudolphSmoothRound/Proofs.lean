module

public import Frontier.RudolphSmoothRound.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology FormalMultilinearSeries Polynomial
open scoped ContDiff Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets

open Frontier.RudolphSmoothDetour
open Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothPolar Frontier.RudolphSmoothIdentify
namespace Frontier.RudolphSmoothRound

variable {m : ℕ} {a : ℕ → ℂ} {y : ℂ → ℂ} {r ρ : ℝ} {R : ℝ × ℂ → ℝ}

private lemma radial {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ circle1) :
    ‖s • z‖ = s := by
  rw [norm_smul,Real.norm_of_nonneg hs.le,show ‖z‖ = 1 from hz,mul_one]

private lemma short (L : Levels m y r ρ R) {u : ℂ} (hu : ‖u‖ ≤ ρ) :
    ‖(ρ^m)⁻¹ • y u‖ < 1 := by
  have p := pow_pos L.good.1 m
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_lt_iff₀ p,mul_one]
  exact L.thin u hu

private lemma bounds (L : Levels m y r ρ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ circle1) :
    ‖R (t,z) • z‖ ≤ ρ := (radial (L.positive _ ht _ hz) hz).trans_le (L.upper _ ht _ hz)

private lemma av (L : Levels m y r ρ R) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ circle1, AnalyticAt ℝ (vertical m y ρ R) (t,z) ∧
      ‖vertical m y ρ R (t,z)‖ < 1 := by
  intro t ht z hz
  have ar : AnalyticAt ℝ (fun p : ℝ × ℂ => R p • p.2) (t,z) :=
    (L.analytic t ht z hz).smul analyticAt_snd
  have ay := (L.good.2.2 _ (bounds L ht hz)).1.restrictScalars (𝕜 := ℝ)
  exact ⟨(analyticAt_const (v := (ρ^m)⁻¹)).smul (ay.comp_of_eq ar rfl),
    short L (bounds L ht hz)⟩

private lemma distinct (h : Normalized m a y r) (L : Levels m y r ρ R)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Sheets m (fun z => vertical m y ρ R (t,z)) := by
  intro z hz w hw e eq
  have ey : y (R (t,z) • z) = y (R (t,w) • w) :=
    smul_right_injective ℂ (inv_pos.mpr (pow_pos L.good.1 m)).ne' eq
  have ez := (L.exact _ ht _ hz _ (L.positive _ ht _ hz)).mpr rfl
  have ew := (L.exact _ ht _ hw _ (L.positive _ ht _ hw)).mpr rfl
  rw [level,ey] at ez
  rw [level] at ew
  have eqp := add_right_cancel (ez.trans ew.symm)
  rw [← pow_mul,← pow_mul] at eqp
  have ee := (pow_left_inj₀ (L.positive _ ht _ hz).le (L.positive _ ht _ hw).le
    (by have := h.positive; omega)).mp eqp
  have eu := h.embedded _ _ ((bounds L ht hz).trans_lt L.good.2.1)
    ((bounds L ht hw).trans_lt L.good.2.1)
    (by rw [Complex.real_smul,Complex.real_smul,mul_pow,mul_pow,e,ee]) ey
  rw [ee] at eu
  exact smul_right_injective ℂ (L.positive _ ht _ hw).ne' eu

private lemma resize (h : Normalized m a y r) (L : Levels m y r ρ R) :
    Track (braid m y ρ) (strand m (fun z => vertical m y ρ R (0,z))) := by
  let c := (ρ^m)⁻¹
  let F : ℝ × ℂ → ℂ := fun p => ((1-p.1) + p.1*c) • y (ρ • p.2)
  have cp : 0 < c := inv_pos.mpr (pow_pos L.good.1 m)
  have fp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (1-t) + t*c := by
    rcases ht.1.eq_or_lt with e|e
    · rw [← e]; simp
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos e cp)
  have af : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ circle1,
      AnalyticAt ℝ F (t,z) ∧ ‖F (t,z)‖ < 1 := by
    intro t ht z hz
    have hρ := radial L.good.1 hz
    have ay := L.good.2.2 _ hρ.le
    have az : AnalyticAt ℝ (fun p : ℝ × ℂ => ρ • p.2) (t,z) :=
      (analyticAt_const (v := ρ)).smul analyticAt_snd
    constructor
    · have ac : AnalyticAt ℝ (fun p : ℝ × ℂ => (1-p.1)+p.1*c) (t,z) :=
        (analyticAt_const.sub analyticAt_fst).add (analyticAt_fst.mul analyticAt_const)
      exact ac.smul ((ay.1.restrictScalars (𝕜 := ℝ)).comp_of_eq az rfl)
    · have c1 : y (ρ • z) ∈ Metric.ball (0 : ℂ) 1 := by simpa using ay.2
      have c2 : c • y (ρ • z) ∈ Metric.ball (0 : ℂ) 1 := by simpa [c] using short L hρ.le
      have combo := convex_ball (0 : ℂ) 1 c1 c2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
      rw [smul_smul,← add_smul,Metric.mem_ball,dist_zero_right] at combo
      exact combo
  have sf : ∀ t ∈ Icc (0 : ℝ) 1, Sheets m (fun z => F (t,z)) := by
    intro t ht z hz w hw e eq
    have ey : y (ρ • z) = y (ρ • w) := smul_right_injective ℂ (fp t ht).ne' eq
    apply smul_right_injective ℂ L.good.1.ne'
    apply h.embedded _ _ ((radial L.good.1 hz).trans_lt L.good.2.1)
      ((radial L.good.1 hw).trans_lt L.good.2.1) _ ey
    dsimp
    rw [mul_pow,mul_pow,e]
  obtain ⟨H,sm,k,h0,h1⟩ := RudolphSmoothBraids.sweep m h.positive F af sf
  refine ⟨H,sm,k,?_,?_⟩
  · intro z hz
    rw [h0 z hz]
    simp [F,braid,strand]
  · intro z hz
    have e := ((L.exact 0 (by simp) z hz ρ L.good.1).mp (by simp [level])).symm
    rw [h1 z hz]
    simp [F,vertical,strand,e,c]

private lemma point (L : Levels m y r ρ R) {z : ℂ} (hz : z ∈ circle1) :
    (ρ^m) • round m y ρ R z = branchMap m y (R (1,z) • z) := by
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hs := L.positive 1 ht z hz
  have hp := pow_pos L.good.1 m
  have eq := (L.exact 1 ht z hz _ hs).mpr rfl
  simp only [level,one_pow,one_mul,normSq_eq_norm_sq] at eq
  have sq : 1 - normSq (vertical m y ρ R (1,z)) = (R (1,z)^m / ρ^m)^2 := by
    rw [vertical,normSq_eq_norm_sq,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
    dsimp only
    field_simp
    linarith
  apply Prod.ext
  · change ρ^m • (Real.sqrt (1 - normSq (vertical m y ρ R (1,z))) • z^m) =
      (R (1,z) • z)^m
    rw [sq,Real.sqrt_sq (div_pos (pow_pos hs _) hp).le,smul_smul,mul_div_cancel₀ _ hp.ne',
      Complex.real_smul,Complex.real_smul,mul_pow,ofReal_pow]
  · exact smul_inv_smul₀ hp.ne' _

theorem round_sweep : Sweep_Stmt := by
  intro m a y r h ρ R L
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 := av L 1 ht
  have k : Knot (round m y ρ R) :=
    strand_knot m h.positive _ (fun z hz =>
      ⟨(h1 z hz).1.comp₂ analyticAt_const analyticAt_id, (h1 z hz).2⟩) (distinct h L 1 ht)
  have tr := RudolphSmoothBraids.sweep m h.positive _ (av L) (distinct h L)
  exact ⟨k,.symm _ _ (.trans _ _ _ (.rel _ _ (resize h L)) (.rel _ _ tr)),fun _ hz => point L hz⟩

theorem section_image : Section_Stmt := by
  intro m a y r h ρ R L
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    dsimp only
    rw [point L hz]
    refine ⟨?_,_,(bounds L ht hz).trans_lt L.good.2.1,rfl⟩
    have hp := L.positive _ ht z hz
    have eq := (L.exact _ ht z hz _ hp).mpr rfl
    simpa only [radiusSq,branchMap,level,one_pow,one_mul,normSq_eq_norm_sq,
      norm_pow,radial hp hz] using eq
  · rintro ⟨eq,u,_,rfl⟩
    have hu : u ≠ 0 := by
      intro e
      subst u
      simp [radiusSq,branchMap,(analytic m a y r h).2,zero_pow h.positive.ne'] at eq
      exact (pow_pos (pow_pos L.good.1 m) 2).ne eq
    let z := ‖u‖⁻¹ • u
    have hp := norm_pos_iff.mpr hu
    have hz : z ∈ circle1 := by
      change ‖‖u‖⁻¹ • u‖ = 1
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
    have eu : ‖u‖ • z = u := smul_inv_smul₀ hp.ne' u
    have e : ‖u‖ = R (1,z) := by
      apply (L.exact 1 ht z hz _ hp).mp
      rw [level,eu,one_pow,one_mul]
      simpa only [radiusSq,branchMap,normSq_eq_norm_sq,norm_pow] using eq
    refine ⟨z,hz,?_⟩
    dsimp only
    rw [point L hz,← e,eu]

theorem model : Model_Stmt := by
  intro m a y r h
  obtain ⟨ts,ht,hm⟩ := realized m a y r h
  refine ⟨ts,ht,hm,?_⟩
  filter_upwards [polar m a y r h] with ρ hp
  obtain ⟨R,L⟩ := hp
  obtain ⟨k,hi,_⟩ := round_sweep m a y r h ρ R L
  exact ⟨_,k,⟨m,a,y,r,ts,ρ,h,ht,rfl,L.good,hi⟩,section_image m a y r h ρ R L⟩

end Frontier.RudolphSmoothRound
end
