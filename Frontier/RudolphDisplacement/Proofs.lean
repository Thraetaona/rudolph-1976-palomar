module

public import Frontier.RudolphDisplacement.Statements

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

open Frontier.RudolphContact FormalMultilinearSeries
namespace Frontier.RudolphDisplacement

private def coeff (a : ℕ → ℂ) (n : ℕ) (ζ : ℂ) (i : ℕ) :=
  if i < n then a i * ζ^i else 0

private lemma series (a : ℕ → ℂ) (n : ℕ) (ζ u : ℂ) :
    _root_.HasSum (fun i => coeff a n ζ i * u^i) (cut a n (ζ*u)) := by
  have eq : cut a n (ζ*u) = ∑ i ∈ Finset.range n, coeff a n ζ i * u^i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [coeff,Finset.mem_range.mp hi,mul_pow,mul_assoc]
  rw [eq]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  simp [coeff,mt Finset.mem_range.mpr hi]

theorem truncate : Truncate_Stmt := by
  intro a t
  refine ⟨⟨coeff a (t.β+1) 1,fun i hi => by simp [coeff,Nat.lt_succ_of_le hi],?_⟩,?_⟩
  · filter_upwards with u
    simpa only [one_mul] using series a (t.β+1) 1 u
  · exact fun u => Finset.sum_range_succ _ _

private lemma order {f : ℂ → ℂ} {g : ℕ → ℂ}
    (h : ∀ᶠ u in 𝓝 (0:ℂ), _root_.HasSum (fun i => g i * u^i) (f u))
    {k : ℕ} (low : ∀ i < k, g i = 0) (nz : g k ≠ 0) : analyticOrderAt f 0 = k := by
  have e : HasFPowerSeriesAt f (ofScalars ℂ g) 0 := by
    apply hasFPowerSeriesAt_iff'.mpr
    simpa only [sub_zero,smul_eq_mul,coeff_ofScalars,mul_comm] using h
  have same (i : ℕ) : g i = iteratedDeriv i f 0 / ↑i.factorial := by
    simpa only [coeff_ofScalars] using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ =>
      p.coeff i) (e.eq_formalMultilinearSeries e.analyticAt.hasFPowerSeriesAt)
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero e.analyticAt).mpr
  refine ⟨fun i hi => ?_,fun e => nz (by rw [same,e,zero_div])⟩
  have v := low i hi
  rw [same] at v
  exact (div_eq_zero_iff.mp v).resolve_right (Nat.cast_ne_zero.mpr i.factorial_ne_zero)

lemma order_product {s : Finset ℂ} (f : ℂ → ℂ → ℂ) (h : ∀ ζ ∈ s, AnalyticAt ℂ (f ζ) 0) :
    analyticOrderAt (fun u => ∏ ζ ∈ s, f ζ u) 0 = ∑ ζ ∈ s, analyticOrderAt (f ζ) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  | @insert ζ s nz ih =>
    have a := h ζ (Finset.mem_insert_self _ _)
    have b : ∀ v ∈ s, AnalyticAt ℂ (f v) 0 := fun v hv => h _ (Finset.mem_insert_of_mem hv)
    have t := analyticOrderAt_mul a (Finset.analyticAt_fun_prod s b)
    simp only [Finset.prod_insert nz,Finset.sum_insert nz,← ih b]
    exact t

lemma analytic_cut (a : ℕ → ℂ) (b : ℕ) (u : ℂ) : AnalyticAt ℂ (cut a b) u :=
  Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.mul (analyticAt_id.pow _)

theorem product : Product_Stmt := by
  rintro m a t _ h y ⟨b,eq,e⟩
  have ay : AnalyticAt ℂ y 0 := by
    refine ⟨ofScalars ℂ b,hasFPowerSeriesAt_iff'.mpr ?_⟩
    simpa only [sub_zero,smul_eq_mul,coeff_ofScalars,mul_comm] using e
  let F := fun (ζ u : ℂ) => y u - cut a t.β (ζ*u)
  have A (ζ : ℂ) (_ : ζ ∈ roots m) : AnalyticAt ℂ (F ζ) 0 :=
    ay.sub ((analytic_cut a t.β _).comp (analyticAt_const.mul analyticAt_id))
  have S (ζ : ℂ) : ∀ᶠ u in 𝓝 (0:ℂ),
      _root_.HasSum (fun i => (b i - coeff a t.β ζ i)*u^i) (F ζ u) := by
    filter_upwards [e] with u hu
    simpa only [sub_mul] using! hu.sub (series a t.β ζ u)
  refine ⟨Finset.analyticAt_fun_prod _ A,(order_product F A).trans (h.total _ ?_ ?_)⟩
  · intro ζ hz
    apply order (S ζ)
    · intro i hi
      have f : a i * ζ^i = a i := by
        by_cases n : a i = 0
        · simp [n]
        obtain ⟨j,hj⟩ := h.lower _ hi n
        rw [hj,pow_mul,(mem_nthRootsFinset h.before _).mp hz,one_pow,mul_one]
      simp [coeff,hi,eq i hi.le,f]
    · simp [coeff,eq _ le_rfl,h.nonzero]
  · intro ζ _ k hk first
    apply order (S ζ)
    · intro i hi
      simp [coeff,hi.trans hk,eq i (hi.trans hk).le,first.1 i hi]
    simp [coeff,hk,eq _ hk.le,sub_ne_zero,Ne.symm first.2]

lemma fixed {m : ℕ} {a : ℕ → ℂ} {t : Stage} (h : Contact m a t)
    {ζ : ℂ} (hz : ζ ∈ roots t.before) (u : ℂ) : cut a t.β (ζ*u) = cut a t.β u := by
  apply Finset.sum_congr rfl
  intro i hi
  by_cases z : a i = 0
  · simp [z]
  obtain ⟨j,e⟩ := h.lower i (Finset.mem_range.mp hi) z
  rw [mul_pow,show ζ^i = 1 by rw [e,pow_mul,(mem_nthRootsFinset h.before _).mp hz,one_pow],one_mul]

private lemma separate {a : ℕ → ℂ} {ζ : ℂ} {k n : ℕ} (f : First a ζ k) (lt : k < n) :
    ∀ᶠ u in 𝓝[≠] (0:ℂ), cut a n (ζ*u) ≠ cut a n u := by
  let y := fun u => cut a n (ζ*u) - cut a n u
  have s : ∀ᶠ u in 𝓝 (0:ℂ), _root_.HasSum
      (fun i => (coeff a n ζ i - coeff a n 1 i) * u^i) (y u) := by
    filter_upwards with u
    simpa only [sub_mul,one_mul] using! (series a n ζ u).sub (series a n 1 u)
  have o : analyticOrderAt y 0 = k := by
    apply order s
    · intro i hi
      simp [coeff,hi.trans lt,f.1 i hi]
    simp [coeff,lt,sub_ne_zero,f.2]
  have a0 : AnalyticAt ℂ y 0 := ((analytic_cut a n _).comp
    (analyticAt_const.mul analyticAt_id)).sub (analytic_cut a n 0)
  rcases a0.eventually_eq_or_eventually_ne (analyticAt_const (v := (0:ℂ))) with z|z
  · exact (ENat.natCast_ne_top k (o.symm.trans (analyticOrderAt_eq_top.mpr z))).elim
  exact z.mono fun _ h => sub_ne_zero.mp h

theorem meridian : Meridian_Stmt := by
  intro m a t mp h
  have s : ∀ᶠ u in 𝓝[≠] (0:ℂ),
      ∀ ζ ∈ roots m, cut a t.β (ζ*u) = cut a t.β u ↔ ζ ∈ roots t.before := by
    refine (Finset.eventually_all _).mpr fun ζ hz => ?_
    by_cases z : ζ ∈ roots t.before
    · exact Eventually.of_forall fun u => iff_of_true (fixed h z u) z
    obtain ⟨_,l,f⟩ := h.different _ hz z
    exact (separate f l).mono fun _ w => iff_of_false w z
  filter_upwards [s] with u hu
  refine ⟨hu,?_⟩
  let F := fun (ζ w : ℂ) => cut a t.β u + w - cut a t.β (ζ*u)
  have aF (ζ : ℂ) : AnalyticAt ℂ (F ζ) 0 := (analyticAt_const.add analyticAt_id).sub analyticAt_const
  refine (order_product (s := roots m) F (fun ζ _ => aF ζ)).trans ?_
  have aliasOne (ζ : ℂ) (z : ζ ∈ roots t.before) : analyticOrderAt (F ζ) 0 = 1 := by
    have e : F ζ = _root_.id := by
      ext w
      simp [F,fixed h z]
    rw [e,analyticOrderAt_id]
  have all (ζ : ℂ) (z : ζ ∈ RudolphContact.roots m \ RudolphContact.roots t.before) : analyticOrderAt (F ζ) 0 = 0 := by
    obtain ⟨b,n⟩ := Finset.mem_sdiff.mp z
    apply (aF _).analyticOrderAt_eq_zero.mpr
    simpa only [F,add_zero,sub_ne_zero] using! Ne.symm (mt (hu _ b).mp n)
  rw [← Finset.sum_sdiff (root_subset mp h.before h.divides),
    Finset.sum_eq_zero all,zero_add,Finset.sum_congr rfl aliasOne,Finset.sum_const,nsmul_eq_mul,
    show (roots t.before).card = t.before from
      (Complex.isPrimitiveRoot_exp t.before h.before.ne').card_nthRootsFinset,mul_one]

end Frontier.RudolphDisplacement
end
