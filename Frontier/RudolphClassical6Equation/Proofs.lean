module

public import Frontier.RudolphClassical6Equation.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
open Set Complex Filter Topology Polynomial
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothUnitary Frontier.RudolphSmoothArc

namespace Frontier.RudolphClassical6Equation

-- Lift and descent through a power map adapted from SmoothPrimitive.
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
private lemma quotient_analytic {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D] {P : ℂ → D} (ha : AnalyticAt ℂ P 0)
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

private lemma rotate {m : ℕ} (hm : 0 < m) {u : ℂ} (hu : u^m = 1) :
    let S := nthRootsFinset m (1:ℂ)
    MapsTo (fun a => a*u) (↑S : Set ℂ) ↑S ∧ InjOn (fun a => a*u) (↑S : Set ℂ) ∧
      SurjOn (fun a => a*u) (↑S : Set ℂ) ↑S := by
  have nz : u ≠ 0 := by intro e; simp [e,zero_pow hm.ne'] at hu
  refine ⟨?_,fun _ _ _ _ h => mul_right_cancel₀ nz h,?_⟩
  · intro a ha
    exact (mem_nthRootsFinset hm _).mpr (by rw [mul_pow,hu,mul_one]; exact (mem_nthRootsFinset hm _).mp ha)
  · intro a ha
    refine ⟨a/u,(mem_nthRootsFinset hm _).mpr ?_,div_mul_cancel₀ _ nz⟩
    rw [div_pow,hu,div_one]
    exact (mem_nthRootsFinset hm _).mp ha

theorem equation : Equation_Stmt := by
  intro m hm y hy
  choose q root using fun z : ℂ => IsAlgClosed.exists_pow_nat_eq z hm
  let S := nthRootsFinset m (1:ℂ)
  let c := fun (t : Finset ℂ) (u : ℂ) => ∑ ζ ∈ S, ∏ ξ ∈ t, -y (ξ * (ζ*u))
  have ac (t) : AnalyticAt ℂ (c t ∘ q) 0 := by
    have a : AnalyticAt ℂ (c t) 0 := by
      apply Finset.analyticAt_fun_sum
      intro ζ _
      apply Finset.analyticAt_fun_prod
      intro ξ _
      exact (hy.comp_of_eq (analyticAt_const.mul (analyticAt_const.mul analyticAt_id))
        (by simp)).neg
    refine (quotient_analytic a hm root ?_).2
    apply Eventually.of_forall
    intro u
    by_cases u0 : u = 0
    · rw [u0,zero_pow hm.ne',eq_zero_of_pow_eq_zero (root 0)]
    obtain ⟨σ,hs,e⟩ := identify hm u0 (root (u^m))
    obtain ⟨k,l,n⟩ := rotate hm hs
    rw [e]
    apply Finset.sum_nbij (fun a => a*σ) (fun _ h => k h) l n
    intro ζ _
    simp only [mul_assoc]
  let g := fun x : E => ∑ t ∈ S.powerset, c t (q x.1) * ∏ _ξ ∈ S \ t, x.2
  have ag : AnalyticAt ℂ g 0 := by
    apply Finset.analyticAt_fun_sum
    intro t _
    exact ((ac t).comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _) rfl).mul
      (Finset.analyticAt_fun_prod _ (fun _ _ => (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _))
  refine ⟨g,ag,?_⟩
  intro x
  let b := fun u : ℂ => ∏ ξ ∈ S, (-y (ξ*u) + x.2)
  have eq (ζ) (hζ : ζ ∈ S) : b (ζ*q x.1) = b (q x.1) := by
    obtain ⟨k,l,n⟩ := rotate hm ((mem_nthRootsFinset hm _).mp hζ)
    apply Finset.prod_nbij (fun a => a*ζ) (fun _ h => k h) l n
    intro ξ _
    simp only [mul_assoc]
  have e : g x = (S.card : ℂ) * b (q x.1) := by
    calc
      g x = ∑ ζ ∈ S, b (ζ*q x.1) := by
        dsimp only [g,c,b]
        simp only [Finset.prod_add,Finset.sum_mul]
        exact Finset.sum_comm
      _ = _ := by
        rw [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul]
  have sp : 0 < S.card := Finset.card_pos.mpr ⟨1,(mem_nthRootsFinset hm _).mpr (one_pow _)⟩
  rw [e,mul_eq_zero,or_iff_right (Nat.cast_ne_zero.mpr sp.ne')]
  unfold b
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨ξ,hξ,h⟩
    refine ⟨ξ*q x.1,Prod.ext ?_ ?_⟩
    · simp only [mul_pow,(mem_nthRootsFinset hm _).mp hξ,one_mul,root]
    · exact (neg_add_eq_zero.mp h).symm
  · rintro ⟨u,e⟩
    have hu : x.1 = u^m := congrArg Prod.fst e
    have hv : x.2 = y u := congrArg Prod.snd e
    obtain ⟨ξ,hξ,r⟩ : ∃ ξ ∈ S, u = ξ*q x.1 := by
      by_cases z : q x.1 = 0
      · have u0 : u = 0 := eq_zero_of_pow_eq_zero
          (hu.symm.trans ((root _).symm.trans (by rw [z,zero_pow hm.ne'])))
        exact ⟨1,(mem_nthRootsFinset hm _).mpr (one_pow _),by rw [u0,z,one_mul]⟩
      obtain ⟨ξ,v,r⟩ := identify hm z (hu.symm.trans (root _).symm)
      exact ⟨ξ,(mem_nthRootsFinset hm _).mpr v,r⟩
    exact ⟨ξ,hξ,by rw [← r,hv,neg_add_cancel]⟩

private lemma reduce (f : E → ℂ) (m : ℕ) (hm : 0 < m)
    (P : Loop) (ha : AnalyticAt ℂ P 0) (p0 : P 0 = 0)
    (lead : ∀ᶠ v in 𝓝 (0:ℂ), (P v).1 = v^m)
    (inside : ∀ᶠ u in 𝓝 (0:ℂ), f (P u) = 0)
    (onto : ∀ U ∈ 𝓝 (0:ℂ), ∃ ε > (0:ℝ), ∀ x, radiusSq x < ε^2 →
      f x = 0 → ∃ u ∈ U, x = P u) :
    ∃ Q, Parametrizes f Q := by
  induction m using Nat.strong_induction_on generalizing P with
  | ind m ih =>
    by_cases hi : ∃ U ∈ 𝓝 (0:ℂ), InjOn P U
    · exact ⟨P,ha,p0,hi,inside,onto⟩
    obtain ⟨ζ,hζ,non,per⟩ := collision hm ha (L := Prod.fst) lead hi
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
      (P ∘ q) qa ?_ ?_ (qt.eventually inside) ?_
    · rw [Function.comp_apply,eq_zero_of_pow_eq_zero (root 0),p0]
    · filter_upwards [qt.eventually lead] with z hz
      change (P (q z)).1 = z^(m/n)
      rw [hz,← show (q z ^ n) ^ (m/n) = z ^ (m/n) by rw [root],
        ← pow_mul,Nat.mul_div_cancel' dvd]
    · intro U hu
      have t : Tendsto (fun z : ℂ => z^n) (𝓝 0) (𝓝 0) := by
        simpa [zero_pow np.ne'] using! (continuous_id.pow n : Continuous (fun u : ℂ => u^n)).tendsto 0
      obtain ⟨ε,hε,g⟩ := onto _ (eq.and (t.eventually_mem hu))
      refine ⟨ε,hε,?_⟩
      intro x hx fx
      obtain ⟨u,⟨a,b⟩,w⟩ := g x hx fx
      exact ⟨u^n,b,w.trans a.symm⟩

theorem graph : Graph_Stmt := by
  intro m hm y hy y0 f eq
  let P := fun u => (u^m,y u)
  have a : AnalyticAt ℂ P 0 := (analyticAt_id.pow m).prod hy
  have p : P 0 = 0 := Prod.ext (zero_pow hm.ne') y0
  refine reduce f m hm P a p (Eventually.of_forall fun _ => rfl) ?_ ?_
  · have t : Tendsto P (𝓝 0) (𝓝 0) := p ▸ a.continuousAt.tendsto
    filter_upwards [t.eventually eq] with u hu
    exact hu.mpr ⟨_,rfl⟩
  · intro U hu
    obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp eq
    let c := min ε (δ^m)
    have cp : 0 < c := lt_min hε (pow_pos hδ _)
    refine ⟨c,cp,?_⟩
    intro x hx fx
    change normSq x.1 + normSq x.2 < c^2 at hx
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hx
    have lt : ‖x.1‖ < c := by nlinarith [sq_nonneg ‖x.2‖]
    have xt : dist x 0 < ε := by
      rw [dist_zero_right,Prod.norm_def]
      exact (max_lt lt (show ‖x.2‖ < c by nlinarith [sq_nonneg ‖x.1‖])).trans_le (min_le_left _ _)
    obtain ⟨u,eu⟩ := (h xt).mp fx
    refine ⟨u,sub ?_,eu⟩
    rw [Metric.mem_ball,dist_zero_right]
    apply lt_of_pow_lt_pow_left₀ m hδ.le
    rw [← norm_pow,← (show x.1 = u^m from congrArg Prod.fst eu)]
    exact lt.trans_le (min_le_right _ _)

end Frontier.RudolphClassical6Equation
end
