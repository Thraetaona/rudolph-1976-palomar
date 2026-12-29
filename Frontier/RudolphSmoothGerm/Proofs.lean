module

public import Frontier.RudolphSmoothGerm.Statements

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
open Frontier.RudolphSmoothRound
open Frontier.RudolphSmoothPositive
open Frontier.RudolphSmoothReparam
namespace Frontier.RudolphSmoothGerm


private lemma straighten {m : ℕ} {h : ℂ → ℂ} (hm : 0 < m) (ha : AnalyticAt ℂ h 0)
    (hn : h 0 ≠ 0) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ A 0 = 0 ∧ B 0 = 0 ∧
      (∀ᶠ u in 𝓝 (0 : ℂ), (A u)^m = u^m * h u) ∧
      (∀ᶠ u in 𝓝 (0 : ℂ), B (A u) = u) ∧ (∀ᶠ v in 𝓝 (0 : ℂ), A (B v) = v) := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (h 0) hm
  have cn : c ≠ 0 := by
    intro e
    exact hn (hc.symm.trans (by rw [e,zero_pow hm.ne']))
  let P := fun z : ℂ => z^m
  have pa : AnalyticAt ℂ P c := analyticAt_id.pow m
  have pd : deriv P c ≠ 0 := by
    rw [show deriv P c = _ from (hasDerivAt_pow m c).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ cn)
  let root := pa.hasStrictDerivAt.localInverse _ _ _ pd
  have ra : AnalyticAt ℂ root (h 0) := by
    rw [← hc]
    exact pa.analyticAt_localInverse pd
  have rh : ∀ᶠ w in 𝓝 (h 0), (root w)^m = w := by
    rw [← hc]
    exact pa.hasStrictDerivAt.eventually_right_inverse pd
  let A := fun u => u * root (h u)
  have a0 : A 0 = 0 := by simp [A]
  have comp := ra.comp ha
  have aa : AnalyticAt ℂ A 0 := analyticAt_id.mul comp
  have ad : deriv A 0 ≠ 0 := by
    have d := (hasDerivAt_id' (0 : ℂ)).mul comp.differentiableAt.hasDerivAt
    rw [show deriv A 0 = _ from d.deriv]
    have e : root (h 0) = c := by
      rw [← hc]
      exact (pa.hasStrictDerivAt.eventually_left_inverse pd).self_of_nhds
    simpa [Function.comp_apply,e] using cn
  let B := aa.hasStrictDerivAt.localInverse _ _ _ ad
  have ba : AnalyticAt ℂ B 0 := by
    have hh : AnalyticAt ℂ B (A 0) := aa.analyticAt_localInverse ad
    rwa [a0] at hh
  have b0 : B 0 = 0 := by
    have hh : B (A 0) = 0 := (aa.hasStrictDerivAt.eventually_left_inverse ad).self_of_nhds
    rwa [a0] at hh
  have ri : ∀ᶠ v in 𝓝 (A 0), A (B v) = v :=
    aa.hasStrictDerivAt.eventually_right_inverse ad
  rw [a0] at ri
  refine ⟨A,B,aa,ba,a0,b0,?_,aa.hasStrictDerivAt.eventually_left_inverse ad,ri⟩
  filter_upwards [ha.continuousAt.tendsto.eventually rh] with u hu
  simp only [A,mul_pow,hu]

private lemma series {B g : ℂ → ℂ} (m : ℕ) (hb : AnalyticAt ℂ B 0) (b0 : B 0 = 0)
    (hg : AnalyticAt ℂ g 0) :
    ∃ a : ℕ → ℂ, (∀ n ≤ m, a n = 0) ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), _root_.HasSum (fun n => a n * v^n) ((B v)^(m+1) * g (B v)) := by
  have db : AnalyticAt ℂ (dslope B 0) 0 := by
    obtain ⟨p,hp⟩ := hb
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  let H := fun v => (dslope B 0 v)^(m+1) * g (B v)
  have ah : AnalyticAt ℂ H 0 := (db.pow _).mul (hg.comp_of_eq hb b0)
  obtain ⟨p,hp⟩ := ah
  let k := m+1
  let a := fun n : ℕ => if n < k then (0 : ℂ) else p.coeff (n-k)
  have z (n : ℕ) (hn : n ≤ m) : a n = 0 := by
    exact ite_eq_left (show n < k by omega)
  refine ⟨a,z,?_⟩
  filter_upwards [hasFPowerSeriesAt_iff'.mp hp] with v hv
  have h0 : ∑ n ∈ Finset.range k, a n * v^n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [z n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)),zero_mul]
  have hs := hv.mul_left (v^k)
  have h1 : v^k * H v = (B v)^k * g (B v) := by
    have e := sub_smul_dslope B 0 v
    rw [b0,sub_zero,sub_zero,smul_eq_mul] at e
    change v^k * ((dslope B 0 v)^k * _) = _
    rw [← mul_assoc,← mul_pow,e]
  rw [h1] at hs
  apply (hasSum_nat_add_iff' k).mp
  rw [h0,sub_zero]
  convert hs using 1
  funext i
  simp only [a,ite_eq_right (show ¬ i+k < k by omega),Nat.add_sub_cancel,
    sub_zero,pow_add,smul_eq_mul]
  ring

theorem normalize : Normalize_Stmt := by
  intro f m h g H
  obtain ⟨A,B,aa,ba,a0,b0,pow,li,ri⟩ := straighten H.positive H.first H.unit
  obtain ⟨a,az,sa⟩ := series m ba b0 H.second
  let y := fun v => (B v)^(m+1) * g (B v)
  have bt : Tendsto B (𝓝 0) (𝓝 0) := by simpa only [b0] using ba.continuousAt.tendsto
  have at0 : Tendsto A (𝓝 0) (𝓝 0) := by simpa only [a0] using aa.continuousAt.tendsto
  have eq : ∀ᶠ v in 𝓝 (0 : ℂ), param m h g (B v) = branchMap m y v := by
    filter_upwards [bt.eventually pow,ri] with v hv ri'
    exact Prod.ext (hv.symm.trans (congrArg (fun z => z^m) ri')) rfl
  obtain ⟨U,hU,inj⟩ := H.injective
  obtain ⟨r,hr,small⟩ := Metric.eventually_nhds_iff.mp
    (sa.and (ri.and (eq.and ((bt.eventually H.inside).and
      (bt.eventually (show ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ U from hU))))))
  have ok (v : ℂ) (hv : ‖v‖ < r) := small (y := v) (by rwa [dist_zero_right])
  have norm : Normalized m a y r := by
    refine ⟨H.positive,hr,az,fun u hu => (ok u hu).1,?_⟩
    intro u v hu hv e1 e2
    obtain ⟨_,ru,eu,_,iu⟩ := ok u hu
    obtain ⟨_,rv,ev,_,iv⟩ := ok v hv
    have e : B u = B v := inj iu iv (eu.trans ((Prod.ext e1 e2).trans ev.symm))
    exact ru.symm.trans ((congrArg A e).trans rv)
  have near : ∀ᶠ u in 𝓝 (0 : ℂ), B (A u) = u ∧ ‖A u‖ < r := by
    filter_upwards [li,at0.eventually (Metric.ball_mem_nhds (0 : ℂ) hr)] with u eu hu
    exact ⟨eu,by simpa using hu⟩
  obtain ⟨ε,he,onto⟩ := H.onto {u | B (A u) = u ∧ ‖A u‖ < r} near
  refine ⟨a,y,r,ε,norm,he,?_⟩
  intro x hx
  constructor
  · intro fx
    obtain ⟨u,⟨eu,hu⟩,e⟩ := onto x hx fx
    refine ⟨A u,hu,?_⟩
    rw [e,← (ok _ hu).2.2.1,eu]
  · rintro ⟨u,hu,rfl⟩
    rw [← (ok _ hu).2.2.1]
    exact (ok _ hu).2.2.2.1

theorem recognize : Recognize_Stmt := by
  intro k f ε he link m h g H
  obtain ⟨a,y,r,δ,hn,hd,hz⟩ := normalize f m h g H
  obtain ⟨ts,ht,hm,hk,ne⟩ := RudolphSmoothReparam.recognize k f ε he link m a y r hn δ hd hz
  exact ⟨a,y,r,ts,hn,ht,hm,hk,ne⟩

end Frontier.RudolphSmoothGerm
end
