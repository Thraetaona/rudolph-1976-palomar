module

public import Frontier.RudolphSmoothNewton.Statements
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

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

open Polynomial
namespace Frontier.RudolphSmoothNewton

private lemma smaller {p : ℂ[X]} {m : ℕ} (hm : 1 < m)
    (hd : p.natDegree = m) (h1 : p.coeff 1 = 0)
    (low : ∃ i < m, p.coeff i ≠ 0) :
    ∃ (c : ℂ) (j : ℕ), 0 < j ∧ j < m ∧
      analyticOrderAt (fun y => p.eval (c+y)) 0 = j := by
  have nz : p ≠ 0 := by
    intro e
    simp [e] at hd
    omega
  have dn : p.degree ≠ 0 := by
    rw [degree_eq_natDegree nz,hd]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root p dn
  let j := rootMultiplicity c p
  obtain ⟨q,e,no⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p nz c
  change p = (X - C c)^j * q at e
  have nq : q ≠ 0 := by
    intro z
    exact no (z.symm ▸ dvd_zero _)
  have hj : j + q.natDegree = m := by
    rw [e,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) nq,
      natDegree_pow,natDegree_X_sub_C,mul_one] at hd
    exact hd
  have lt : j < m := by
    by_contra! bad
    have sq : q.natDegree = 0 := by omega
    have jm : j = m := by omega
    have un : q.coeff 0 ≠ 0 := by
      intro w
      exact nq ((eq_C_of_natDegree_eq_zero sq).trans (by rw [w,map_zero]))
    rw [jm,eq_C_of_natDegree_eq_zero sq] at e
    by_cases z : c = 0
    · obtain ⟨i,hi,ni⟩ := low
      apply ni
      rw [e,z,map_zero,sub_zero,mul_comm,coeff_C_mul_X_pow,ite_eq_right hi.ne]
    rw [e,sub_eq_add_neg,← map_neg,coeff_mul_C,coeff_X_add_C_pow,Nat.choose_one_right] at h1
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr z))
      (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))) un) h1
  refine ⟨c,j,(rootMultiplicity_pos nz).mpr hc,lt,?_⟩
  have a : AnalyticAt ℂ (fun y => p.eval (c+y)) 0 :=
    (p.differentiable.analyticAt _).comp (analyticAt_const.add analyticAt_id)
  refine a.analyticOrderAt_eq_natCast.mpr ⟨fun y => q.eval (c+y),
    (q.differentiable.analyticAt _).comp (analyticAt_const.add analyticAt_id),?_,?_⟩
  · simp only [add_zero]
    exact fun w => no (dvd_iff_isRoot.mpr w)
  filter_upwards with y
  rw [e]
  simp [smul_eq_mul]

theorem root : Root_Stmt := by
  rintro m a u hm h1 nu ⟨i,hi,ni⟩
  let p : ℂ[X] := (∑ k ∈ Finset.range m, C (a k) * X^k) + C u * X^m
  have form (k : ℕ) : p.coeff k =
      (if k < m then a k else 0) + if k = m then u else 0 := by
    simp [p,Finset.sum_ite_eq]
  have hd : p.natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [form,ite_eq_right (not_lt.mpr hk.le),ite_eq_right hk.ne',add_zero]
    · simpa [form] using nu
  have s : p.coeff 1 = 0 := by simp [form,hm,h1,hm.ne]
  have l : p.coeff i ≠ 0 := by simpa [form,hi,hi.ne] using ni
  obtain ⟨c,j,hj,lt,o⟩ := smaller hm hd s ⟨_,hi,l⟩
  refine ⟨c,j,hj,lt,?_⟩
  simpa [p,eval_finsetSum,mul_comm u] using o

private lemma coefficient (a : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (h0 : a 0 = 0) :
    ∃ (v : ℕ) (u : ℂ → ℂ), 0 < v ∧ AnalyticAt ℂ u 0 ∧
      (u 0 = 0 ↔ ∀ᶠ x in 𝓝 (0:ℂ), a x = 0) ∧
      ∀ᶠ x in 𝓝 (0:ℂ), a x = x^v * u x := by
  by_cases h : ∀ᶠ x in 𝓝 (0:ℂ), a x = 0
  · exact ⟨1,fun _ => 0,one_pos,analyticAt_const,iff_of_true rfl h,by simpa using h⟩
  obtain ⟨v,u,b,n,e⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  have hv : 0 < v := by
    by_contra! hv
    have g := e.self_of_nhds
    simp [Nat.eq_zero_of_le_zero hv,h0] at g
    exact n g.symm
  refine ⟨v,u,hv,b,iff_of_false n h,?_⟩
  filter_upwards [e] with x hx
  simpa [smul_eq_mul] using hx

theorem weight : Weight_Stmt := by
  rintro m a h ⟨j,hj,hne⟩
  have all (i : ℕ) : ∃ (v : ℕ) (u : ℂ → ℂ), i < m → 0 < v ∧ AnalyticAt ℂ u 0 ∧
      (u 0 = 0 ↔ ∀ᶠ x in 𝓝 (0:ℂ), a i x = 0) ∧
      ∀ᶠ x in 𝓝 (0:ℂ), a i x = x^v * u x := by
    by_cases hi : i < m
    · obtain ⟨v,u,l⟩ := coefficient (a i) (h i hi).1 (h i hi).2
      exact ⟨v,u,fun _ => l⟩
    exact ⟨0,fun _ => 0,fun q => (hi q).elim⟩
  choose v u hv using all
  let S := (Finset.range m).filter (fun i => u i 0 ≠ 0)
  have J : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
    fun w => hne ((hv j hj).2.2.1.mp w)⟩
  obtain ⟨k,hk,le⟩ := S.exists_min_image (fun i => (v i : ℚ) / (m-i:ℕ)) ⟨j,J⟩
  obtain ⟨km,nk⟩ := Finset.mem_filter.mp hk
  have lk := Finset.mem_range.mp km
  let d := m-k
  let q := v k
  have pd : 0 < d := Nat.sub_pos_of_lt lk
  have pq : 0 < q := (hv k lk).1
  let b := fun (i : ℕ) (t : ℂ) =>
    if u i 0 = 0 then 0 else t^(d * v i - q * (m-i)) * u i (t^d)
  refine ⟨d,q,b,pd,pq,⟨k,lk,?_⟩,?_⟩
  · simp [b,d,q,nk,mul_comm,zero_pow pd.ne']
  intro i hi
  obtain ⟨_,au,zu,eu⟩ := hv i hi
  have pw : AnalyticAt ℂ (fun t : ℂ => t^d) 0 := analyticAt_id.pow d
  have tend : Tendsto (fun t : ℂ => t^d) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow pd.ne'] using pw.continuousAt.tendsto
  by_cases hn : u i 0 = 0
  · simp only [b,hn,ite_true]
    refine ⟨analyticAt_const,fun _ => trivial,?_⟩
    filter_upwards [tend.eventually (zu.mp hn)] with t ht
    simp [ht]
  have ord : q*(m-i) ≤ d*v i := by
    have low := le i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hn⟩)
    have pos : 0 < m-i := Nat.sub_pos_of_lt hi
    have w := (div_le_div_iff₀ (by exact_mod_cast pd : 0 < (d:ℚ))
      (by exact_mod_cast pos : 0 < ((m-i:ℕ):ℚ))).mp low
    rw [mul_comm d]
    exact_mod_cast w
  simp only [b,hn,ite_false]
  refine ⟨(analyticAt_id.pow _).mul (au.comp_of_eq pw (zero_pow pd.ne')),
    fun z => (hn (zu.mpr z)).elim,?_⟩
  filter_upwards [tend.eventually eu] with t ht
  rw [ht,← pow_mul,← pow_mul,mul_right_comm,mul_assoc,← mul_assoc,← mul_assoc,← pow_add,← pow_add]
  have w : q*(m-i) + q*i = q*m := by rw [← Nat.mul_add,Nat.sub_add_cancel hi.le]
  rw [show d*v i + q*i = q*m + (d*v i - q*(m-i)) by omega]

end Frontier.RudolphSmoothNewton
end
