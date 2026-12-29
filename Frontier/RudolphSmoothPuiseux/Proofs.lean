module

public import Frontier.RudolphSmoothPuiseux.Statements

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

open Frontier.RudolphSmoothPrimitive
namespace Frontier.RudolphSmoothPuiseux

private lemma fiber (t y : ℂ) : HasDerivAt (fun u : ℂ => (t,u)) (0,1) y := by
  have h := ((ContinuousLinearMap.inr ℂ ℂ ℂ).hasDerivAt (x := y)).const_add ((t,0) : E)
  simpa [ContinuousLinearMap.inr_apply,Prod.mk_add_mk] using h

private def vertical (f : E → ℂ) (z : E) := deriv (fun y => f (z.1,y)) z.2

private lemma derivative {f : E → ℂ} {z : E} (h : AnalyticAt ℂ f z) :
    vertical f z = fderiv ℂ f z (0,1) :=
  (h.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2 (fiber z.1 z.2)).deriv

private lemma analytic {f : E → ℂ} (h : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (vertical f) 0 := by
  let L := ContinuousLinearMap.apply ℂ ℂ ((0,1) : E)
  apply ((L.analyticAt _).comp h.fderiv).congr
  filter_upwards [h.eventually_analyticAt] with z hz
  exact (derivative hz).symm

private lemma simple {f : E → ℂ} (h : AnalyticAt ℂ f 0) (z : f 0 = 0)
    (n : vertical f 0 ≠ 0) :
    ∃ p : ℂ → ℂ, AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), f (t,p t) = 0 := by
  let F : E → E := fun u => (u.1,f u)
  let L := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (fderiv ℂ f 0)
  have inj : L.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u e
    change (u.1, fderiv ℂ f 0 u) = (0,0) at e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have v : u = u.2 • ((0,1) : E) := by ext <;> simp [e1]
    have w := e2
    rw [v,map_smul,smul_eq_mul,← derivative h] at w
    exact Prod.ext e1 ((mul_eq_zero.mp w).resolve_right n)
  let I := ContinuousLinearEquiv.ofBijective L inj
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp inj)))
  have d : HasStrictFDerivAt F (I : E →L[ℂ] E) 0 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt.prodMk h.hasStrictFDerivAt
  have a : AnalyticAt ℂ F 0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).prod h
  let B := d.toOpenPartialHomeomorph F
  have f0 : F 0 = 0 := Prod.ext rfl z
  have src : (0:E) ∈ B.target := f0 ▸ d.image_mem_toOpenPartialHomeomorph_target
  have b0 : B.symm 0 = 0 := by
    have t : B.symm (F 0) = 0 := d.eventually_left_inverse.self_of_nhds
    rwa [f0] at t
  have b : AnalyticAt ℂ B.symm 0 :=
    B.analyticAt_symm (i := I) src (by rw [b0]; exact a)
      (by rw [b0]; exact d.hasFDerivAt.fderiv)
  have x : AnalyticAt ℂ (fun t : ℂ => (t,(0:ℂ))) 0 := analyticAt_id.prod analyticAt_const
  refine ⟨fun t => (B.symm (t,0)).2,
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (b.comp_of_eq x rfl),?_,?_⟩
  · exact congrArg Prod.snd b0
  filter_upwards [x.continuousAt.preimage_mem_nhds (B.open_target.mem_nhds src)] with t ht
  have e : ((B.symm (t,0)).1,f (B.symm (t,0))) = (t,0) := B.right_inv ht
  have u : (t,(B.symm (t,0)).2) = B.symm (t,0) := Prod.ext (Prod.mk.inj e).1.symm rfl
  exact (congrArg f u).trans (Prod.mk.inj e).2

private lemma centered {f : E → ℂ} (h : AnalyticAt ℂ f 0)
    {n : ℕ} (n0 : 0 < n) {p : ℂ → ℂ} (a : AnalyticAt ℂ p 0) (p0 : p 0 = 0)
    (v : ∀ᶠ t in 𝓝 (0:ℂ), vertical f (t^n,p t) = 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), deriv (fun y => f (t^n,p t+y)) 0 = 0 := by
  have t0 : Tendsto (fun t : ℂ => (t^n,p t)) (𝓝 0) (𝓝 (0:E)) := by
    have b : AnalyticAt ℂ (fun t : ℂ => (t^n,p t)) 0 := (analyticAt_id.pow n).prod a
    simpa [zero_pow n0.ne',p0] using! b.continuousAt.tendsto
  filter_upwards [v,t0.eventually h.eventually_analyticAt] with t w atp
  have b : HasDerivAt (fun y => f (t^n,y)) (vertical f (t^n,p t)) (p t) :=
    (atp.differentiableAt.hasFDerivAt.comp_hasDerivAt _ (fiber (t^n) (p t))).differentiableAt.hasDerivAt
  have g : HasDerivAt (fun y => f (t^n,y)) (vertical f (t^n,p t)) (p t + 0) := by
    rwa [add_zero]
  simpa only [w,mul_one] using! (g.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add (p t))).deriv

theorem ramify : Section_Stmt := by
  intro f m
  induction m using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    intro h mp o
    have A : AnalyticAt ℂ (fun y => f (0,y)) 0 :=
      h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have z : f 0 = 0 := A.analyticOrderAt_ne_zero.mp (o.symm ▸ Nat.cast_ne_zero.mpr mp.ne')
    have vo : analyticOrderAt (fun y => vertical f (0,y)) 0 = ((m-1:ℕ) : ℕ∞) := by
      apply analyticOrderAt_deriv_of_pos A
      rw [← Nat.cast_succ,show (m-1).succ = m by omega,o]
    by_cases e : m = 1
    · have a : AnalyticAt ℂ (fun y => vertical f (0,y)) 0 :=
        (analytic h).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have n : vertical f 0 ≠ 0 := a.analyticOrderAt_eq_zero.mp (by simpa [e] using vo)
      obtain ⟨p,ap,p0,r⟩ := simple h z n
      exact ⟨1,p,one_pos,ap,p0,by simpa using r⟩
    have hm : 1 < m := by omega
    obtain ⟨n,p,np,ap,p0,v⟩ := ih (m-1) (by omega) (vertical f) (analytic h) (by omega) vo
    let F : E → ℂ := fun z => f (z.1^n,p z.1+z.2)
    have ax : AnalyticAt ℂ (fun z : E => z.1) 0 := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have ay : AnalyticAt ℂ (fun z : E => z.2) 0 := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    have af : AnalyticAt ℂ F 0 := h.comp_of_eq
      ((ax.pow n).prod ((ap.comp_of_eq ax rfl).add ay)) (by simp [zero_pow np.ne',p0])
    have of' : analyticOrderAt (fun y => F (0,y)) 0 = m := by
      simpa [F,zero_pow np.ne',p0] using o
    by_cases zero : ∀ᶠ t in 𝓝 (0:ℂ), F (t,0) = 0
    · exact ⟨n,p,np,ap,p0,by simpa [F] using zero⟩
    obtain ⟨d,q,j,c,g,pd,pq,pj,lt,ag,og,eq⟩ :=
      RudolphSmoothEdge.edge F m af hm of' (centered h np ap p0 v) zero
    obtain ⟨l,u,pl,au,u0,inside⟩ := ih j lt g ag pj og
    have lp : 0 < l*d := Nat.mul_pos pl pd
    refine ⟨l*d*n,fun t => p (t^(l*d)) + (t^l)^q * (c+u t),Nat.mul_pos lp np,
      (ap.comp_of_eq (analyticAt_id.pow _) (zero_pow lp.ne')).add
        (((analyticAt_id.pow l).pow q).mul (analyticAt_const.add au)),?_,?_⟩
    · simp [zero_pow lp.ne',zero_pow pl.ne',zero_pow pq.ne',p0]
    have tend : Tendsto (fun t : ℂ => (t^l,u t)) (𝓝 0) (𝓝 (0:E)) := by
      have b : AnalyticAt ℂ (fun t : ℂ => (t^l,u t)) 0 := (analyticAt_id.pow l).prod au
      simpa [zero_pow pl.ne',u0] using! b.continuousAt.tendsto
    filter_upwards [tend.eventually eq,inside] with t w it
    simpa only [F,← pow_mul,it,mul_zero] using w

theorem curve : Curve_Stmt := by
  intro f h z
  have a : AnalyticAt ℂ (fun y => f (0,y)) 0 :=
    h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  by_cases flat : ∀ᶠ y in 𝓝 (0:ℂ), f (0,y) = 0
  · refine ⟨fun y => (0,y),analyticAt_const.prod analyticAt_id,rfl,?_,flat⟩
    intro e
    obtain ⟨t,ht,nt⟩ := ((e.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ))).exists
    exact nt (congrArg Prod.snd ht)
  obtain ⟨m,g,ag,ng,eq⟩ := a.exists_eventuallyEq_pow_smul_nonzero_iff.mpr flat
  have o := a.analyticOrderAt_eq_natCast.mpr ⟨g,ag,ng,eq⟩
  have mp : 0 < m := Nat.pos_of_ne_zero fun bad =>
    a.analyticOrderAt_ne_zero.mpr z (by rw [o,bad,Nat.cast_zero])
  obtain ⟨n,p,np,ap,p0,e⟩ := ramify f m h mp o
  refine ⟨fun t => (t^n,p t),(analyticAt_id.pow n).prod ap,
    Prod.ext (zero_pow np.ne') p0,?_,e⟩
  intro zero
  obtain ⟨t,ht,nt⟩ := ((zero.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ))).exists
  exact nt (eq_zero_of_pow_eq_zero (congrArg Prod.fst ht))

theorem algebraic : Algebraic_Stmt := by
  rintro k ⟨_,f,ε,pos,z,_,reg,links⟩
  have lt : radiusSq 0 < ε^2 := by simpa [radiusSq] using pow_pos pos 2
  exact recognize k f ε pos links (curve f (reg 0 lt).1 z)

end Frontier.RudolphSmoothPuiseux
end
