module

public import Frontier.RudolphSheetProduct.Statements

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


open Frontier.RudolphContact Frontier.RudolphDisplacement
namespace Frontier.RudolphSheetProduct

lemma pull {m : ℕ} {a : ℕ → ℂ} {t : Stage} (h : Contact m a t) (u : ℂ) :
    center a t (u^t.before) = cut a t.β u := by
  apply Finset.sum_congr rfl
  intro i hi
  by_cases z : a i = 0
  · simp [z]
  rw [← pow_mul,Nat.mul_div_cancel' (h.lower i (Finset.mem_range.mp hi) z)]

lemma positive {m : ℕ} {a : ℕ → ℂ} {t : Stage} (mp : 0 < m) (h : Contact m a t) :
    0 < m/t.before := Nat.div_pos (Nat.le_of_dvd mp h.divides) h.before

lemma root_nz {m : ℕ} {ζ : ℂ} (mp : 0 < m) (h : ζ ∈ roots m) : ζ ≠ 0 := by
  intro z
  have h' := (mem_nthRootsFinset mp _).mp h
  rw [z,zero_pow mp.ne'] at h'
  exact zero_ne_one h'

private lemma fiber {m e : ℕ} (mp : 0 < m) (ep : 0 < e) (d : e ∣ m) {ξ : ℂ}
    (hξ : ξ ∈ roots (m/e)) :
    ((RudolphContact.roots m).filter (fun ζ => ζ^e = ξ)).card = e := by
  have k := (mem_nthRootsFinset (Nat.div_pos (Nat.le_of_dvd mp d) ep) _).mp hξ
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ξ ep
  have hm : x^m = 1 := by rw [← Nat.mul_div_cancel' d,pow_mul,hx,k]
  have nz := root_nz mp ((mem_nthRootsFinset mp _).mpr hm)
  refine Eq.trans ?_ (show (roots e).card = e from
    (Complex.isPrimitiveRoot_exp e ep.ne').card_nthRootsFinset)
  apply Finset.card_bij (fun z _ => z/x)
  · intro z h
    apply (mem_nthRootsFinset ep _).mpr
    rw [div_pow,(Finset.mem_filter.mp h).2,← hx,div_self (pow_ne_zero _ nz)]
  · exact fun _ _ _ _ eq => (div_left_inj' nz).mp eq
  · intro w hw
    refine ⟨w*x,Finset.mem_filter.mpr ⟨(mem_nthRootsFinset mp _).mpr ?_,?_⟩,mul_div_cancel_right₀ _ nz⟩
    · rw [mul_pow,hm,(mem_nthRootsFinset mp _).mp (root_subset mp ep d hw),one_mul]
    rw [mul_pow,(mem_nthRootsFinset ep _).mp hw,one_mul,hx]

private lemma power {m : ℕ} {a : ℕ → ℂ} {t : Stage} (mp : 0 < m) (h : Contact m a t) (u w : ℂ) :
    reduced m a t (u^t.before) w ^ t.before = raw m a t u w := by
  have p (ζ : ℂ) (hz : ζ ∈ roots m) : ζ^t.before ∈ roots (m/t.before) := by
    apply (mem_nthRootsFinset (positive mp h) _).mpr
    rw [← pow_mul,Nat.mul_div_cancel' h.divides,(mem_nthRootsFinset mp _).mp hz]
  unfold reduced raw
  rw [← Finset.prod_fiberwise_of_maps_to p,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro ξ hξ
  have eq (ζ : ℂ) (hz : ζ ∈ (RudolphContact.roots m).filter (fun ζ => ζ^t.before = ξ)) :
      w - cut a t.β (ζ*u) = w - center a t (ξ*u^t.before) := by
    rw [← (Finset.mem_filter.mp hz).2,← mul_pow,pull h]
  rw [Finset.prod_congr rfl eq,Finset.prod_const,fiber mp h.before h.divides hξ]

lemma analytic_center (a : ℕ → ℂ) (t : Stage) (v : ℂ) : AnalyticAt ℂ (center a t) v :=
  Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (analyticAt_id.pow _)

private lemma invariant {m : ℕ} {a : ℕ → ℂ} {t : Stage} (mp : 0 < m) (h : Contact m a t)
    {x y : ℂ} (e : x^(m/t.before) = y^(m/t.before)) (w : ℂ) :
    reduced m a t x w = reduced m a t y w := by
  have p := positive mp h
  by_cases z : y = 0
  · rw [z,zero_pow p.ne'] at e
    rw [(pow_eq_zero_iff p.ne').mp e,z]
  have nx : x ≠ 0 := (pow_ne_zero_iff p.ne').mp (by rw [e]; exact pow_ne_zero _ z)
  apply Finset.prod_bij' (fun ξ _ => ξ*x/y) (fun ξ _ => ξ*y/x)
  · intro ξ hx
    apply (mem_nthRootsFinset p _).mpr
    rw [div_pow,mul_pow,(mem_nthRootsFinset p _).mp hx,e,one_mul,div_self (pow_ne_zero _ z)]
  · intro ξ hx
    apply (mem_nthRootsFinset p _).mpr
    rw [div_pow,mul_pow,(mem_nthRootsFinset p _).mp hx,← e,one_mul,div_self (pow_ne_zero _ nx)]
  · intro ξ _
    rw [div_mul_cancel₀ _ z,mul_div_cancel_right₀ _ nx]
  · intro ξ _
    rw [div_mul_cancel₀ _ nx,mul_div_cancel_right₀ _ z]
  · intro ξ _
    rw [div_mul_cancel₀ _ z]

theorem reduce : Reduce_Stmt := by
  intro m a t mp h
  refine ⟨pull h,power mp h,?_⟩
  have p := positive mp h
  choose f hf using fun x : ℂ => IsAlgClosed.exists_pow_nat_eq x p
  let F := fun z : E => reduced m a t (f z.1) z.2
  have eq (x w : ℂ) : F (x^(m/t.before),w) = reduced m a t x w :=
    invariant mp h (hf _) w
  refine ⟨⟨F,?_⟩,eq⟩
  let : NeZero (m/t.before) := ⟨p.ne'⟩
  apply ((Complex.isOpenQuotientMap_pow (m/t.before)).prodMap
    (IsOpenQuotientMap.id (X := ℂ))).isQuotientMap.continuous_iff.mpr
  change Continuous (fun z : E => F (z.1^(m/t.before),z.2))
  simp_rw [eq]
  apply continuous_finsetProd
  intro ξ _
  have c : Continuous (center a t) := continuous_iff_continuousAt.mpr fun v =>
    (analytic_center a t v).continuousAt
  exact continuous_snd.sub (c.comp (continuous_const.mul continuous_fst))

private lemma cancel {e n : ℕ} (ep : 0 < e) {F H : ℂ → ℂ}
    (A : AnalyticAt ℂ F 0) (pow : ∀ z, F z ^ e = H z)
    (h : analyticOrderAt H 0 = ↑(e*n)) : analyticOrderAt F 0 = ↑n := by
  have eq : F ^ e = H := funext pow
  rw [← eq,analyticOrderAt_pow A,nsmul_eq_mul] at h
  generalize analyticOrderAt F 0 = v at *
  cases v using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (Nat.cast_ne_zero.mpr ep.ne')] at h
    exact (ENat.natCast_ne_top _ h.symm).elim
  | coe v =>
    rw [← Nat.cast_mul] at h
    exact congrArg _ (Nat.eq_of_mul_eq_mul_left ep (ENat.natCast_inj.mp h))

theorem orders : Orders_Stmt := by
  intro m a t mp h
  constructor
  · intro y hy
    have ay : AnalyticAt ℂ y 0 := by
      obtain ⟨b,_,e⟩ := hy
      refine ⟨FormalMultilinearSeries.ofScalars ℂ b,hasFPowerSeriesAt_iff'.mpr ?_⟩
      simpa only [sub_zero,smul_eq_mul,FormalMultilinearSeries.coeff_ofScalars,mul_comm] using e
    have A : AnalyticAt ℂ (fun u => reduced m a t (u^t.before) (y u)) 0 :=
      Finset.analyticAt_fun_prod _ fun ξ _ =>
        ay.sub ((analytic_center a t _).comp (analyticAt_const.mul (analyticAt_id.pow _)))
    exact ⟨A,cancel h.before A (fun u => power mp h u (y u)) (product _ _ _ mp h y hy).2⟩
  filter_upwards [meridian _ _ _ mp h] with u hu
  have A : AnalyticAt ℂ (fun w => reduced m a t (u^t.before) (cut a t.β u + w)) 0 :=
    Finset.analyticAt_fun_prod _ fun _ _ => (analyticAt_const.add analyticAt_id).sub analyticAt_const
  refine ⟨A,?_⟩
  rw [← Nat.cast_one (R := ℕ∞)]
  exact cancel h.before A (fun w => power mp h u (cut a t.β u + w)) (by rw [mul_one]; exact hu.2)

end Frontier.RudolphSheetProduct
end
