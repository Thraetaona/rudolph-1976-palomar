module

public import Frontier.RudolphCableTube.Statements

@[expose] public section



set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth
open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Polynomial

open Frontier.RudolphContact Frontier.RudolphDisplacement Frontier.RudolphSheetProduct
open Frontier.RudolphCableDegree Frontier.RudolphSmoothBraids
open Frontier.RudolphLongitude
namespace Frontier.RudolphCableTube

private lemma gap {a : ℕ → ℂ} {t : Stage} {ζ : ℂ} {k : ℕ}
    (lt : k < t.β) (first : First a ζ k) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ),
      2 * width a t ‖u‖ < ‖cut a t.β (ζ*u) - cut a t.β u‖ := by
  let f := fun u : ℂ =>
    ∑ j ∈ Finset.range t.β, (a j * ζ^j - a j)*u^(j-k)
  have c : Continuous f := by unfold f; fun_prop
  have F : f 0 = a k * ζ^k - a k := by
    unfold f
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr lt)]
    · simp
    intro i _ ne
    rcases lt_or_gt_of_ne ne with l|g
    · simp [first.1 _ l]
    simp [zero_pow (Nat.sub_pos_of_lt g).ne']
  have eq (u : ℂ) : cut a t.β (ζ*u) - cut a t.β u = f u * u^k := by
    unfold cut f
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow,← mul_assoc]
    by_cases l : i < k
    · simp [first.1 _ l]
    rw [mul_assoc (_ - _),← pow_add,Nat.sub_add_cancel (le_of_not_gt l),sub_mul]
  have n : ‖f 0‖ > 0 := norm_pos_iff.mpr (by rw [F]; exact sub_ne_zero.mpr first.2)
  have E : ∀ᶠ u in 𝓝 (0:ℂ), 2 * ‖a t.β‖ * ‖u‖^(t.β-k) < ‖f u‖ := by
    have c' : Continuous (fun u : ℂ => 2 * ‖a t.β‖ * ‖u‖^(t.β-k)) := by fun_prop
    apply (isOpen_lt c' c.norm).mem_nhds
    simp only [Set.mem_ofPred_eq,norm_zero,zero_pow (Nat.sub_pos_of_lt lt).ne',mul_zero]
    exact n
  filter_upwards [E.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u h hu
  have q : u ≠ 0 := hu
  have e : ‖u‖^t.β = ‖u‖^(t.β-k)*‖u‖^k := by rw [← pow_add,Nat.sub_add_cancel lt.le]
  rw [eq,norm_mul,norm_pow,width,← mul_assoc,e,← mul_assoc]
  exact mul_lt_mul_of_pos_right h (pow_pos (norm_pos_iff.mpr q) k)

theorem separate : Separate_Stmt := by
  intro m a t _ h
  apply (Finset.eventually_all _).mpr
  intro ζ hz
  by_cases p : ζ ∈ roots t.before
  · exact Eventually.of_forall fun _ np => (np p).elim
  obtain ⟨_,l,f⟩ := h.different _ hz p
  exact (gap l f).mono fun _ d _ => d

private lemma unit {z : ℂ} (h : z ∈ circle1) : z ≠ 0 := by
  intro e
  exact zero_ne_one (by simpa [e] using (show ‖z‖ = 1 from h) : (0:ℝ) = 1)

private lemma inject {m : ℕ} {a : ℕ → ℂ} {t : Stage} (mp : 0 < m) (h : Contact m a t)
    {r : ℝ} (rp : 0 < r)
    (sep : ∀ u : ℂ, ‖u‖ = r → ∀ ζ ∈ roots m, ζ ∉ roots t.before →
      2 * width a t ‖u‖ < ‖cut a t.β (ζ*u) - cut a t.β u‖)
    {x y u v : ℂ} (hx : x ∈ circle1) (hy : y ∈ circle1)
    (hu : ‖u‖ ≤ width a t r) (hv : ‖v‖ ≤ width a t r)
    (arg : x^(m/t.before) = y^(m/t.before))
    (e : center a t (r^t.before • x) + u = center a t (r^t.before • y) + v) :
    x = y ∧ u = v := by
  have goal : x = y := by
    obtain ⟨z,hz,rfl⟩ := root_circle hx h.before
    obtain ⟨w,hw,rfl⟩ := root_circle hy h.before
    simp only [← pow_mul,Nat.mul_div_cancel' h.divides] at arg
    rw [pow_scale,pow_scale,pull h,pull h] at e
    have p : z/w ∈ roots m := (mem_nthRootsFinset mp _).mpr
      (by rw [div_pow,arg,div_self (pow_ne_zero _ (unit hw))])
    by_contra ne
    have d := sep (r • w) (norm_rad rp hw) _ p (fun l => ne (by
      have q := (mem_nthRootsFinset h.before _).mp l
      rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (unit hw))] at q
      exact q))
    have q : z/w * (r • w) = r • z := by
      rw [mul_smul_comm,div_mul_cancel₀ _ (unit hw)]
    rw [norm_rad rp hw,q,show cut a t.β (r • z) - cut a t.β (r • w) = v-u from
      sub_eq_sub_iff_add_eq_add.mpr (by rwa [add_comm v])] at d
    exact d.not_ge ((norm_sub_le _ _).trans (by linarith))
  subst y
  exact ⟨rfl,add_left_cancel e⟩

private lemma tile {m : ℕ} {a : ℕ → ℂ} {t : Stage} (h : Contact m a t) (d : t.after ∣ t.β)
    (r : ℝ) (z : ℂ) :
    cable a t (r^t.after • z) = center a t (r^t.before • z^t.p) + shift a t r z := by
  unfold cable shift
  rw [← pow_scale,← pow_mul,h.length,Complex.real_smul (x := r^t.after),mul_pow,ofReal_pow,
    ← pow_mul,Nat.mul_div_cancel' d,mul_assoc]

private lemma shift_norm (a : ℕ → ℂ) (t : Stage) {r : ℝ} (rp : 0 < r) {z : ℂ}
    (hz : z ∈ circle1) : ‖shift a t r z‖ = width a t r := by
  simp only [shift,width,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg rp.le,
    show ‖z‖ = 1 from hz,one_pow,mul_one]

private lemma cp {m : ℕ} {a : ℕ → ℂ} {t : Stage} (h : Contact m a t)
    (d : t.after = t.before.gcd t.β) :
    t.p.Coprime (t.β/t.after) := by
  have C := Nat.coprime_div_gcd_div_gcd (d ▸ h.after)
  have eq : t.before / t.after = t.p := by
    rw [← h.length,Nat.mul_div_cancel_left _ h.after]
  rwa [← d,eq] at C

private lemma unit_pow {x : ℂ} (hx : x ∈ circle1) (n : ℕ) : x^n ∈ circle1 := by
  change ‖x^n‖ = 1
  rw [norm_pow,show ‖x‖ = 1 from hx,one_pow]

private lemma values {m : ℕ} {a : ℕ → ℂ} {t : Stage} (h : Contact m a t)
    (az : a 0 = 0) (b : 0 < t.β) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ circle1, ∀ v : ℂ, ‖v‖ ≤ width a t r →
      ‖center a t (r^t.before • z) + v‖ < 1 := by
  have c0 : center a t 0 = 0 := by
    simpa only [zero_pow h.before.ne'] using (pull h 0).trans (cut_zero az _)
  have c := small_disk (analytic_center a t 0).continuousAt (by rw [c0,norm_zero]; norm_num)
  have d : ∀ᶠ r in 𝓝 (0:ℝ), width a t r < 1/2 := by
    have w : width a t 0 < 1/2 := by simp [width,zero_pow b.ne']
    exact (show Continuous (width a t) by unfold width; fun_prop).continuousAt.eventually
      (gt_mem_nhds w)
  filter_upwards [(to_zero h.before).eventually c,d.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r small slim rp
  intro z hz v hv
  apply lt_of_le_of_lt (norm_add_le _ _)
  have q := small _ (norm_rad (pow_pos (show 0 < r from rp) t.before) hz).le
  linarith

private lemma round_chart {x w : ℂ} (hx : x ∈ circle1) (hw : ‖w‖ < 1) :
    0 < Real.sqrt (1 - normSq w) ∧ chart x w ∈ sphere3 := by
  have p : 0 < 1 - normSq w := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  refine ⟨Real.sqrt_pos.mpr p,?_⟩
  change normSq (Real.sqrt (1 - normSq w) • x) + normSq w = 1
  rw [normSq_eq_norm_sq,norm_smul_of_nonneg (Real.sqrt_nonneg _),
    show ‖x‖ = 1 from hx,mul_one,Real.sq_sqrt p.le,sub_add_cancel]

private lemma stage {m : ℕ} {a : ℕ → ℂ} {t : Stage} (mp : 0 < m) (h : Contact m a t)
    (az : a 0 = 0) (d : t.after = t.before.gcd t.β) (b : 0 < t.β)
    (p : 2 ≤ t.p) (prim : t.p.Coprime t.q) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (∃ F : C(E,ℂ), Framing m a t r F) → Cabling m a t r := by
  have div : t.after ∣ t.β := by rw [d]; exact Nat.gcd_dvd_right _ _
  filter_upwards [self_mem_nhdsWithin,values h az b,punctured (separate _ _ _ mp h)]
    with r rp small sep
  change 0 < r at rp
  have widthP : 0 < width a t r := mul_pos (norm_pos_iff.mpr h.nonzero) (pow_pos rp _)
  have nz : ‖(0:ℂ)‖ ≤ width a t r := by rw [norm_zero]; exact widthP.le
  intro frame
  refine ⟨widthP,?_,?_,?_,?_,?_,?_,?_,prim,frame⟩
  · unfold tube chart
    have c : Continuous (center a t) :=
      continuous_iff_continuousAt.mpr fun z => (analytic_center _ _ z).continuousAt
    fun_prop
  · rintro ⟨x,u⟩ ⟨hx,hu⟩
    exact (round_chart (unit_pow hx _) (small _ hx _ hu)).2
  · rintro ⟨x,u⟩ ⟨hx,hu⟩ ⟨y,v⟩ ⟨hy,hv⟩ E
    have q := congrArg Prod.snd E
    have i := congrArg Prod.fst E
    simp only [tube,chart] at i q
    rw [← q] at i
    have C := (round_chart hx (small x hx u hu)).1
    obtain ⟨e,f⟩ := inject mp h rp sep hx hy hu hv (smul_right_injective ℂ C.ne' i) q
    exact Prod.ext e f
  · intro z
    simp [RudolphLongitude.core,braid,strand,tube,chart]
  · intro z hz
    refine ⟨shift_norm _ _ rp hz,?_⟩
    simp only [satellite,braid,strand,tube,chart,tile h div,← pow_mul,mul_comm t.p]
  · apply strand_knot _ (positive mp h)
    · intro z hz
      have c := small _ hz _ nz
      rw [add_zero] at c
      refine ⟨?_,c⟩
      simp only [Complex.real_smul]
      exact ((analytic_center a t _).comp (analyticAt_const.mul analyticAt_id)).restrictScalars
    · intro x hx y hy e f
      exact (inject mp h rp sep hx hy nz nz e (congrArg (· + (0:ℂ)) f)).1
  · apply strand_knot _ (Nat.mul_pos (positive mp h) (by omega))
    · intro z hz
      have c := small _ (unit_pow hz t.p) _ (shift_norm a t rp hz).le
      rw [← tile h div] at c
      refine ⟨?_,c⟩
      simp only [Complex.real_smul]
      exact ((analytic_cable a t _).comp (analyticAt_const.mul analyticAt_id)).restrictScalars
    · intro x hx y hy e f
      simp only [tile h div] at f
      rw [mul_comm,pow_mul,pow_mul] at e
      obtain ⟨i,j⟩ := inject mp h rp sep (unit_pow hx _) (unit_pow hy _)
        (shift_norm a t rp hx).le (shift_norm a t rp hy).le e f
      unfold shift at j
      have ne : a t.β * (r:ℂ)^t.β ≠ 0 := mul_ne_zero h.nonzero (pow_ne_zero _
        (ofReal_ne_zero.mpr rp.ne'))
      have k := mul_left_cancel₀ ne j
      have one : (x/y)^t.p.gcd (t.β/t.after) = 1 := pow_gcd_eq_one.mpr
        ⟨by rw [div_pow,i,div_self (pow_ne_zero _ (unit hy))],
          by rw [div_pow,k,div_self (pow_ne_zero _ (unit hy))]⟩
      rw [(cp h d).gcd_eq_one,pow_one,div_eq_one_iff_eq (unit hy)] at one
      exact one

theorem cabling : Cabling_Stmt := by
  intro m a ts mp az T
  let : DecidableEq Stage := Classical.decEq _
  have e : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ ts.toFinset,
      (∃ F : C(E,ℂ), Framing m a t r F) → Cabling m a t r := by
    apply (Finset.eventually_all _).mpr
    intro t ht
    obtain ⟨h,d,b,p,q⟩ := tower _ _ _ mp az T _ (List.mem_toFinset.mp ht)
    exact stage mp h (az _ (Nat.zero_le _)) d b p q
  filter_upwards [e,longitude _ _ _ mp az T] with r h f
  exact fun t ht => h _ (List.mem_toFinset.mpr ht) (f t ht)

end Frontier.RudolphCableTube
end
