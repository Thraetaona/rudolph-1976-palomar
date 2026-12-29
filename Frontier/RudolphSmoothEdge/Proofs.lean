module

public import Frontier.RudolphSmoothEdge.Statements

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

namespace Frontier.RudolphSmoothEdge

private lemma evaluate {m : ℕ} (hm : 1 < m) (a : ℕ → ℂ) (f g : ℂ → ℂ)
    (ag : AnalyticAt ℂ g 0)
    (e : ∀ᶠ y in 𝓝 (0:ℂ), f y = (∑ i ∈ Finset.range m, a i * y^i) + y^m * g y) :
    f 0 = a 0 ∧ deriv f 0 = a 1 := by
  constructor
  · rw [e.self_of_nhds,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [zero_pow (show m ≠ 0 by omega)]
    · intro i _ ni
      rw [zero_pow ni,mul_zero]
  have h : HasDerivAt (fun y : ℂ => ∑ i ∈ Finset.range m, a i * y^i)
      (∑ i ∈ Finset.range m, a i * (i * (0:ℂ)^(i-1))) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow i (0:ℂ)).const_mul (a i))
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr hm)] at h
  · have d := h.fun_add ((hasDerivAt_pow m 0).fun_mul ag.differentiableAt.hasDerivAt)
    simpa [zero_pow (show m ≠ 0 by omega),zero_pow (show m-1 ≠ 0 by omega)] using
      (d.congr_of_eventuallyEq e).deriv
  · intro i _ ni
    by_cases iz : i = 0
    · simp [iz]
    simp [zero_pow (show i-1 ≠ 0 by omega)]

theorem edge : Edge_Stmt := by
  intro f m h hm o crit ne
  obtain ⟨a,u,au,nu,ha,ex⟩ := RudolphSmoothDivision.expand f m h o
  have axis : Tendsto (fun t : ℂ => (t,(0:ℂ))) (𝓝 0) (𝓝 (0:E)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have atax : ∀ᶠ t in 𝓝 (0:ℂ), f (t,0) = a 0 t ∧ a 1 t = 0 := by
    filter_upwards [axis.eventually ex.eventually_nhds,axis.eventually au.eventually_analyticAt,
      crit] with t e b v
    have vt : Tendsto (fun y : ℂ => (t,y)) (𝓝 0) (𝓝 (t,0)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    obtain ⟨r,s⟩ := evaluate hm (fun i => a i t) (fun y => f (t,y)) (fun y => u (t,y))
      (b.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) (vt.eventually e)
    exact ⟨r,s.symm.trans v⟩
  have n : ¬ ∀ᶠ t in 𝓝 (0:ℂ), a 0 t = 0 := by
    intro w
    apply ne
    filter_upwards [atax,w] with t e g
    exact e.1.trans g
  obtain ⟨d,q,b,pd,pq,low,hb⟩ :=
    RudolphSmoothNewton.weight m a ha ⟨0,by omega,n⟩
  obtain ⟨c,j,pj,lt,ord⟩ := RudolphSmoothNewton.root m (fun i => b i 0) (u 0) hm
    ((hb 1 hm).2.1 (atax.mono fun _ z => z.2)) nu low
  let U := fun z : E => (z.1^d,z.1^q * (c+z.2))
  let g := fun z : E => (∑ i ∈ Finset.range m, b i z.1 * (c+z.2)^i) +
      (c+z.2)^m * u (U z)
  have ax : AnalyticAt ℂ (fun z : E => z.1) 0 := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have ay : AnalyticAt ℂ (fun z : E => z.2) 0 := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  have cy : AnalyticAt ℂ (fun z : E => c+z.2) 0 := analyticAt_const.add ay
  have aU : AnalyticAt ℂ U 0 := (ax.pow d).prod ((ax.pow q).mul cy)
  have at0 (y : ℂ) : U (0,y) = 0 := by
    simp [U,zero_pow pd.ne',zero_pow pq.ne']
  have G : AnalyticAt ℂ g 0 := by
    apply AnalyticAt.add
    · apply Finset.analyticAt_fun_sum
      intro i hi
      exact (((hb i (Finset.mem_range.mp hi)).1).comp_of_eq ax rfl).mul (cy.pow i)
    · exact (cy.pow m).mul (au.comp_of_eq aU (at0 0))
  refine ⟨d,q,j,c,g,pd,pq,pj,lt,G,?_,?_⟩
  · simpa only [g,at0] using ord
  have te : Tendsto U (𝓝 0) (𝓝 0) := by
    simpa only [show U 0 = 0 from at0 0] using aU.continuousAt.tendsto
  have all : ∀ᶠ z in 𝓝 (0:E), ∀ i ∈ Finset.range m,
      a i (z.1^d) * (z.1^q)^i = z.1^(q*m) * b i z.1 :=
    (Finset.eventually_all _).mpr fun i hi =>
      ax.continuousAt.tendsto.eventually (hb i (Finset.mem_range.mp hi)).2.2
  filter_upwards [te.eventually ex,all] with z e v
  change f (U z) = _
  rw [e]
  dsimp only [U,g]
  rw [mul_add (z.1^(q*m)),Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,← mul_assoc,v i hi,mul_assoc]
  rw [mul_pow,← pow_mul,mul_assoc]

end Frontier.RudolphSmoothEdge
end
