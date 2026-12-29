module

public import Frontier.RudolphClassical6Branch.Statements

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

namespace Frontier.RudolphClassical6Branch
open Frontier.RudolphClassical6Projection

private lemma on_zero {f : E → ℂ} {P} (h : Parametrizes f P) {g : E → ℂ}
    (e : ∀ᶠ u in 𝓝 (0:ℂ), g (P u) = 0) :
    ∀ᶠ x in 𝓝 (0:E), f x = 0 → g x = 0 := by
  obtain ⟨ε,p,r⟩ := h.onto {u | g (P u) = 0} e
  have s : radiusSq 0 < ε^2 := by simpa [radiusSq] using pow_pos p 2
  filter_upwards [RudolphAmbientPatch.rsmooth.continuous.continuousAt.eventually
    (gt_mem_nhds s)] with x hx
  intro h
  obtain ⟨u,m,eq⟩ := r x hx h
  rw [eq]
  exact m

theorem prime : Prime_Stmt := by
  intro f P h g k ag ak e
  have gp := ag.comp_of_eq h.analytic h.center
  have kp := ak.comp_of_eq h.analytic h.center
  have t : Tendsto P (𝓝 0) (𝓝 0) := by simpa [h.center] using h.analytic.continuousAt.tendsto
  rcases gp.eventually_eq_zero_or_eventually_ne_zero with l|l
  · exact .inl (on_zero h l)
  rcases kp.eventually_eq_zero_or_eventually_ne_zero with r|r
  · exact .inr (on_zero h r)
  obtain ⟨u,⟨hg,hk⟩,s,hu⟩ := ((l.and r).and
    (((t.eventually e).and h.inside).filter_mono nhdsWithin_le_nhds)).exists
  exact (mul_ne_zero hg hk (s hu)).elim

private lemma vertical {f : E → ℂ} (s : Singular f) (p : PrimeZero f)
    (flat : ∀ᶠ y in 𝓝 (0:ℂ), f (0,y) = 0) : ∃ P, Parametrizes f P := by
  let τ := (ContinuousLinearEquiv.prodComm ℂ ℂ ℂ).toContinuousLinearMap
  have a := s.2.2.self_of_nhds.1
  have t : Tendsto τ (𝓝 (0:E)) (𝓝 0) := by simpa using τ.continuous.tendsto 0
  obtain ⟨q,aq,eq⟩ := RudolphSmoothDivision.division (f ∘ τ) (a.comp_of_eq
    (τ.analyticAt _) (map_zero _))
  let g := q ∘ τ
  have ag : AnalyticAt ℂ g 0 := aq.comp_of_eq (τ.analyticAt _) (map_zero _)
  have e : ∀ᶠ x in 𝓝 (0:E), f x = x.1 * g x := by
    filter_upwards [t.eventually eq,continuousAt_snd.eventually flat] with x hx hy
    change f x = f (0,x.2) + x.1 * g x at hx
    rwa [hy,zero_add] at hx
  have af : AnalyticAt ℂ (fun x : E => x.1) 0 := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  rcases p _ _ af ag (e.mono fun _ h m => h.symm.trans m) with axis | excess
  · refine ⟨fun u => (0,u),analyticAt_const.prod analyticAt_id,rfl,
      ⟨univ,univ_mem,fun _ _ _ _ he => congrArg Prod.snd he⟩,flat,?_⟩
    intro U hu
    have j : ∀ᶠ x in 𝓝 (0:E), x.2 ∈ U := continuousAt_snd.preimage_mem_nhds hu
    obtain ⟨δ,hδ,small⟩ := Metric.eventually_nhds_iff.mp (axis.and j)
    refine ⟨δ,hδ,?_⟩
    intro x hx fx
    have d : dist x 0 < δ := by
      rw [dist_zero_right,Prod.norm_def]
      change normSq x.1 + normSq x.2 < δ^2 at hx
      rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hx
      exact max_lt (by nlinarith [sq_nonneg ‖x.2‖]) (by nlinarith [sq_nonneg ‖x.1‖])
    exact ⟨x.2,(small d).2,Prod.ext ((small d).1 fx) rfl⟩
  · have sy : Tendsto (fun u : ℂ => ((0:ℂ),u)) (𝓝 0) (𝓝 (0:E)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    have near := excess.and (s.2.2.and (ag.eventually_analyticAt.and (eventually_eventually_nhds.mpr e)))
    obtain ⟨u,⟨fu,ex,reg,au,nu⟩,nz⟩ := (((flat.and (sy.eventually near)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ))).exists
    apply (reg.2 fu (fun h => nz (congrArg Prod.snd h))).elim
    have ev : f =ᶠ[𝓝 ((0:ℂ),u)] (fun x : E => x.1) * g := nu
    have dv := (hasFDerivAt_fst (𝕜 := ℂ) (p := ((0:ℂ),u))).mul au.differentiableAt.hasFDerivAt
    rw [ev.fderiv_eq,dv.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp [ex fu]

theorem param : Param_Stmt := by
  intro f s
  refine ⟨?_,fun ⟨_,h⟩ => prime _ _ h⟩
  intro hp
  by_cases h : ∀ᶠ y in 𝓝 (0:ℂ), f (0,y) = 0
  · exact vertical s hp h
  have a := s.2.2.self_of_nhds.1
  have b : AnalyticAt ℂ (fun y => f (0,y)) 0 :=
    a.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨m,g,ag,ng,eq⟩ := b.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  have z := b.analyticOrderAt_eq_natCast.mpr ⟨g,ag,ng,eq⟩
  apply (projection m f a z 1 one_pos).2 f s.1 hp
  apply Eventually.of_forall
  intro x
  refine ⟨fun h => ⟨x.1,pow_one _,h⟩,?_⟩
  rintro ⟨u,e,j⟩
  rw [pow_one] at e
  subst u
  exact j

private lemma levels {g : E → ℂ} {P : Loop} (h : Parametrizes g P) :
    ∃ δ > (0:ℝ), ∀ s ∈ Ioo (0:ℝ) δ, ∃ k, PositiveLink g s k := by
  obtain ⟨U,m,b,c,rot,G,_⟩ := align g P h
  obtain ⟨a,y,r,ε,n,hε,hz⟩ := RudolphSmoothGerm.normalize _ _ _ _ G
  obtain ⟨_,_,_,δ,p,links⟩ := RudolphSmoothPositive.links m a y r n _ ε hε hz
  refine ⟨δ,p,?_⟩
  intro s hs
  obtain ⟨l,hl,_⟩ := links s hs
  have back : ∀ x, radiusSq (U.symm x) = radiusSq x := fun x =>
    (rot.1 (U.symm x)).symm.trans (congrArg radiusSq (U.apply_symm_apply x))
  have H := _root_.Frontier.RudolphSmoothUnitary.preserve U.symm back _ s l hl
  have e : (g ∘ U.symm) ∘ U.symm.symm = g := by funext x; simp
  rw [e] at H
  exact ⟨_,H⟩

theorem full : Full_Stmt := by
  intro f h
  constructor
  · intro p
    obtain ⟨P,r⟩ := (param _ h).mp p
    exact levels r
  · rintro ⟨ε,e,hs⟩
    obtain ⟨P,hP⟩ := RudolphSmoothPrimitive.primitive _
      (RudolphSmoothPuiseux.curve f h.2.2.self_of_nhds.1 h.1)
    exact prime f P (exhaust _ _ hP ε e hs)

end Frontier.RudolphClassical6Branch
end
