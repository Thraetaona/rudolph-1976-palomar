module

public import Frontier.RudolphSmoothPrimitive.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology Polynomial
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify Frontier.RudolphSmoothArc
namespace Frontier.RudolphSmoothPrimitive

private lemma identify {m : ℕ} (_hm : 0 < m) {u v : ℂ} (hu : u ≠ 0)
    (he : v^m = u^m) : ∃ ζ : ℂ, ζ^m = 1 ∧ v = ζ * u :=
  ⟨v/u,by rw [div_pow,he,div_self (pow_ne_zero _ hu)],(div_mul_cancel₀ _ hu).symm⟩

private lemma collision {m : ℕ} (hm : 0 < m) {P : Loop} (ha : AnalyticAt ℂ P 0)
    {L : E → ℂ} (lead : ∀ᶠ v in 𝓝 (0:ℂ), L (P v) = v^m)
    (bad : ¬ ∃ U ∈ 𝓝 (0:ℂ), InjOn P U) :
    ∃ ζ : ℂ, ζ^m = 1 ∧ ζ ≠ 1 ∧ ∀ᶠ u in 𝓝 (0:ℂ), P (ζ*u) = P u := by
  by_contra hn
  have away : ∀ᶠ u in 𝓝[≠] (0:ℂ), ∀ ζ ∈ nthRootsFinset m (1:ℂ), ζ ≠ 1 → P (ζ*u) ≠ P u := by
    apply (Finset.eventually_all _).mpr
    intro ζ hζ
    by_cases e : ζ = 1
    · exact Eventually.of_forall (fun _ h => (h e).elim)
    have b : AnalyticAt ℂ (fun u => P (ζ*u)) 0 :=
      ha.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)
    rcases b.eventually_eq_or_eventually_ne ha with v|v
    · exact (hn ⟨ζ,(mem_nthRootsFinset hm _).mp hζ,e,v⟩).elim
    exact v.mono (fun _ h _ => h)
  have H := lead.and (eventually_nhdsWithin_iff.mp away)
  obtain ⟨W,hW,s⟩ := H.exists_mem
  apply bad
  refine ⟨W,hW,?_⟩
  intro u hu v hv eq
  have pe : v^m = u^m := (s v hv).1.symm.trans ((congrArg L eq.symm).trans (s u hu).1)
  by_cases u0 : u = 0
  · rw [u0,zero_pow hm.ne'] at pe
    exact u0.trans (eq_zero_of_pow_eq_zero pe).symm
  obtain ⟨ζ,hζ,rfl⟩ := identify hm u0 pe
  by_cases e : ζ = 1
  · rw [e,one_mul]
  exact ((s u hu).2 u0 ζ ((mem_nthRootsFinset hm _).mpr hζ) e eq.symm).elim

private lemma descends {P : Loop} {ζ : ℂ}
    (per : ∀ᶠ u in 𝓝 (0:ℂ), P (ζ*u) = P u)
    {n : ℕ} (np : 0 < n) (pr : IsPrimitiveRoot ζ n)
    (q : ℂ → ℂ) (root : ∀ z, q z ^ n = z) :
    ∀ᶠ u in 𝓝 (0:ℂ), P (q (u^n)) = P u := by
  have step (i : ℕ) : ∀ᶠ u in 𝓝 (0:ℂ), P (ζ^i*u) = P u := by
    induction i with
    | zero => simp
    | succ i ih =>
      have t : Tendsto (fun u : ℂ => ζ^i*u) (𝓝 0) (𝓝 0) := by
        have c : Continuous (fun u : ℂ => ζ^i*u) := by fun_prop
        simpa only [mul_zero] using c.tendsto 0
      filter_upwards [ih,t.eventually per] with u a b
      rw [pow_succ',mul_assoc,b,a]
  have all : ∀ᶠ u in 𝓝 (0:ℂ), ∀ i ∈ Finset.range n, P (ζ^i*u) = P u :=
    (Finset.eventually_all _).mpr (fun i _ => step i)
  filter_upwards [all] with u hu
  by_cases u0 : u = 0
  · have h0 := root 0
    rw [u0,zero_pow np.ne',eq_zero_of_pow_eq_zero h0]
  obtain ⟨ξ,e,f⟩ := identify np u0 (root (u^n))
  let _ : NeZero n := ⟨np.ne'⟩
  obtain ⟨i,hi,ei⟩ := pr.eq_pow_of_pow_eq_one e
  rw [f,← ei,hu i (Finset.mem_range.mpr hi)]

/-- A chosen root is continuous at zero. Away from zero the composition
with P agrees locally with a holomorphic branch, regardless of the choice. -/
private lemma quotient_analytic {P : Loop} (ha : AnalyticAt ℂ P 0)
    {n : ℕ} (np : 0 < n) {q : ℂ → ℂ} (root : ∀ z, q z ^ n = z)
    (eq : ∀ᶠ u in 𝓝 (0:ℂ), P (q (u^n)) = P u) :
    Tendsto q (𝓝 0) (𝓝 0) ∧ AnalyticAt ℂ (P ∘ q) 0 := by
  have q0 : q 0 = 0 := eq_zero_of_pow_eq_zero (root 0)
  have qt : Tendsto q (𝓝 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (pow_pos ep n)] with z hz
    rw [dist_zero_right]
    apply lt_of_pow_lt_pow_left₀ n ep.le
    rw [← norm_pow,root]
    simpa using hz
  refine ⟨qt,Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    (ha.continuousAt.comp_of_eq (show ContinuousAt q 0 by
      rw [ContinuousAt,q0]; exact qt) q0)⟩
  obtain ⟨V,sub,op,v0⟩ := mem_nhds_iff.mp (ha.eventually_analyticAt.and eq)
  filter_upwards [(qt.eventually_mem (op.mem_nhds v0)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz zn
  have nz : q z ≠ 0 := by
    intro bad
    exact zn ((root z).symm.trans (by rw [bad,zero_pow np.ne']))
  let F := fun w : ℂ => w^n
  have fa : AnalyticAt ℂ F (q z) := analyticAt_id.pow n
  have d : deriv F (q z) ≠ 0 := by
    rw [show deriv F (q z) = _ from (hasDerivAt_pow n (q z)).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr np.ne') (pow_ne_zero _ nz)
  let B := fa.hasStrictDerivAt.localInverse _ _ _ d
  have bz : B z = q z := by
    have h : B (F (q z)) = q z :=
      (fa.hasStrictDerivAt.eventually_left_inverse d).self_of_nhds
    rwa [show F (q z) = z from root z] at h
  have ba : AnalyticAt ℂ B z := by
    have h : AnalyticAt ℂ B (F (q z)) := fa.analyticAt_localInverse d
    rwa [show F (q z) = z from root z] at h
  have e : ∀ᶠ x in 𝓝 z, F (B x) = x := by
    have h : ∀ᶠ x in 𝓝 (F (q z)), F (B x) = x := fa.hasStrictDerivAt.eventually_right_inverse d
    rwa [show F (q z) = z from root z] at h
  have stay : ∀ᶠ x in 𝓝 z, B x ∈ V :=
    ba.continuousAt.preimage_mem_nhds (op.mem_nhds (bz.symm ▸ hz))
  apply AnalyticAt.differentiableAt
  apply ((sub hz).1.comp_of_eq ba bz).congr
  filter_upwards [e,stay] with x ex hx
  exact (sub hx).2.symm.trans (congrArg (P ∘ q) ex)

private lemma reduce (f : E → ℂ) (L : E → ℂ) (m : ℕ) (hm : 0 < m)
    (P : Loop) (ha : AnalyticAt ℂ P 0) (p0 : P 0 = 0)
    (lead : ∀ᶠ v in 𝓝 (0:ℂ), L (P v) = v^m)
    (inside : ∀ᶠ u in 𝓝 (0:ℂ), f (P u) = 0) :
    ∃ Q, Arc f Q := by
  induction m using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases hi : ∃ U ∈ 𝓝 (0:ℂ), InjOn P U
    · exact ⟨P,ha,p0,hi,inside⟩
    obtain ⟨ζ,hζ,non,per⟩ := collision hm ha lead hi
    let n := orderOf ζ
    have dvd : n ∣ m := orderOf_dvd_of_pow_eq_one hζ
    have np := Nat.pos_of_dvd_of_pos dvd hm
    have big : 1 < n := by
      have ne : n ≠ 1 := by
        intro e
        have p : ζ^n = 1 := pow_orderOf_eq_one _
        rw [e,pow_one] at p
        exact non p
      omega
    choose q root using fun z : ℂ => IsAlgClosed.exists_pow_nat_eq z np
    have eq := descends per np (IsPrimitiveRoot.orderOf ζ) q root
    obtain ⟨qt,qa⟩ := quotient_analytic ha np root eq
    refine ih (m/n) (Nat.div_lt_self hm big) (Nat.div_pos (Nat.le_of_dvd hm dvd) np)
      (P ∘ q) qa ?_ ?_ (qt.eventually inside)
    · rw [Function.comp_apply,eq_zero_of_pow_eq_zero (root 0),p0]
    · filter_upwards [qt.eventually lead] with z hz
      change L (P (q z)) = z^(m/n)
      rw [hz,← show (q z ^ n) ^ (m/n) = z ^ (m/n) by rw [root],
        ← pow_mul,Nat.mul_div_cancel' dvd]

/-- Scalar local straightening, following the inherited Germ proof. -/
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

theorem primitive : Primitive_Stmt := by
  rintro f ⟨P,ha,p0,nz,inside⟩
  have proj : ∃ L : E →L[ℂ] ℂ, ¬ ∀ᶠ z in 𝓝 (0:ℂ), L (P z) = 0 := by
    by_contra! bad
    apply nz
    have a := not_not.mp (show ¬¬ ∀ᶠ z in 𝓝 (0:ℂ), (P z).1 = 0 from
      fun h => h (bad (ContinuousLinearMap.fst ℂ ℂ ℂ)))
    have b := bad (ContinuousLinearMap.snd ℂ ℂ ℂ)
    filter_upwards [a,b] with z hz hq
    exact Prod.ext hz hq
  obtain ⟨L,no⟩ := proj
  have aa := (L.analyticAt _).comp ha
  obtain ⟨m,h,ah,hn,eq⟩ := aa.exists_eventuallyEq_pow_smul_nonzero_iff.mpr no
  have hm : 0 < m := by
    by_contra! b
    have z := eq.self_of_nhds
    simp [Nat.eq_zero_of_le_zero b,p0] at z
    exact hn z.symm
  obtain ⟨A,B,_,ba,_,b0,pow,_,ri⟩ := straighten hm ah hn
  have bt : Tendsto B (𝓝 0) (𝓝 0) := by simpa only [b0] using ba.continuousAt.tendsto
  refine reduce f L m hm (P ∘ B) (ha.comp_of_eq ba b0)
    (by rw [Function.comp_apply,b0,p0]) ?_ (bt.eventually inside)
  filter_upwards [bt.eventually eq,bt.eventually pow,ri] with z e p r
  rw [sub_zero,smul_eq_mul] at e
  exact e.trans (p.symm.trans (congrArg (fun x => x^m) r))

theorem recognize : Recognize_Stmt := by
  intro k f ε ep links h
  obtain ⟨Q,q⟩ := primitive f h
  exact RudolphSmoothArc.recognize k f ε ep links Q q

end Frontier.RudolphSmoothPrimitive
end
