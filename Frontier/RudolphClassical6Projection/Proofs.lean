module

public import Frontier.RudolphClassical6Projection.Statements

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

namespace Frontier.RudolphClassical6Projection
open Frontier.RudolphClassical6Equation

private lemma split {A B : E → Prop} (a : Resolved A) (b : Resolved B)
    {C : E → Prop} (e : ∀ᶠ x in 𝓝 (0:E), C x ↔ A x ∨ B x) : Resolved C := by
  obtain ⟨g,ag,eg⟩ := a.1
  obtain ⟨h,ah,eh⟩ := b.1
  have eq : ∀ᶠ x in 𝓝 (0:E), g x * h x = 0 ↔ C x := by
    filter_upwards [e,eg,eh] with x hx s t
    rw [mul_eq_zero,s,t,hx]
  refine ⟨⟨_,ag.mul ah,eq⟩,?_⟩
  intro f f0 p u
  have ev : ∀ᶠ x in 𝓝 (0:E), f x = 0 → g x * h x = 0 := by
    filter_upwards [u,eq] with x j k
    exact fun m => k.mpr (j.mp m)
  rcases p _ _ ag ah ev with l | r
  · apply a.2 f f0 p
    filter_upwards [l,u,e,eg] with x hx j k s
    exact ⟨fun v => s.mp (hx v),fun v => j.mpr (k.mpr (.inl v))⟩
  · apply b.2 f f0 p
    filter_upwards [r,u,e,eh] with x hx j k s
    exact ⟨fun v => s.mp (hx v),fun v => j.mpr (k.mpr (.inr v))⟩

theorem factor : Factor_Stmt := by
  intro f af m h
  obtain ⟨n,y,np,ay,y0,eq⟩ := RudolphSmoothPuiseux.ramify f (m+1) af (Nat.succ_pos _) h
  have a : AnalyticAt ℂ (fun z : E => z.1) 0 := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have b : AnalyticAt ℂ (fun z : E => z.2) 0 := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  let H := fun x : E => f (x.1^n,y x.1+x.2)
  have aH : AnalyticAt ℂ H 0 := af.comp_of_eq
    ((a.pow n).prod ((ay.comp_of_eq a rfl).add b)) (by simp [zero_pow np.ne',y0])
  obtain ⟨q,aq,d⟩ := RudolphSmoothDivision.division _ aH
  let T := fun x : E => (x.1,x.2-y x.1)
  have aT : AnalyticAt ℂ T 0 := a.prod (b.sub (ay.comp_of_eq a rfl))
  have zT : T 0 = 0 := by simp [T,y0]
  let g := q ∘ T
  have ag : AnalyticAt ℂ g 0 := aq.comp_of_eq aT zT
  have t : Tendsto T (𝓝 0) (𝓝 0) := by simpa only [zT] using aT.continuousAt.tendsto
  have e : ∀ᶠ z in 𝓝 (0:E), f (z.1^n,z.2) = (z.2-y z.1) * g z := by
    filter_upwards [t.eventually d,continuousAt_fst.eventually eq] with x he hx
    simpa [H,T,g,hx] using he
  refine ⟨n,y,g,np,ay,y0,ag,?_,e⟩
  let h' := fun u => g (0,u)
  have ah : AnalyticAt ℂ h' 0 := ag.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have sy : Tendsto (fun u : ℂ => ((0:ℂ),u)) (𝓝 0) (𝓝 (0:E)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have ve : (fun u => f (0,u)) =ᶠ[𝓝 (0:ℂ)] id * h' := by
    filter_upwards [sy.eventually e] with u hu
    simpa [zero_pow np.ne',y0,h'] using hu
  rw [analyticOrderAt_congr ve,analyticOrderAt_mul analyticAt_id ah,analyticOrderAt_id,
    Nat.cast_add,Nat.cast_one,add_comm (m:ℕ∞)] at h
  exact WithTop.add_left_cancel ENat.one_ne_top h

private lemma roots {n : ℕ} (_hn : 0 < n) {P : E → Prop} (p : ∀ᶠ z in 𝓝 (0:E), P z) :
    ∀ᶠ x in 𝓝 (0:E), ∀ u : ℂ, u^n = x.1 → P (u,x.2) := by
  obtain ⟨δ,hδ,s⟩ := Metric.eventually_nhds_iff.mp p
  filter_upwards [Metric.ball_mem_nhds (0:E) (lt_min hδ (pow_pos hδ n))] with x hx
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def] at hx
  intro u hu
  apply s
  rw [dist_zero_right,Prod.norm_def]
  obtain ⟨q,r⟩ := lt_min_iff.mp hx
  refine max_lt ?_ (max_lt_iff.mp q).2
  apply lt_of_pow_lt_pow_left₀ n hδ.le
  rw [← norm_pow,hu]
  exact (max_lt_iff.mp r).1

theorem projection : Projection_Stmt := by
  intro m
  induction m with
  | zero =>
    intro f af h n hn
    have a : AnalyticAt ℂ (fun u => f (0,u)) 0 :=
      af.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have nz : f 0 ≠ 0 := a.analyticOrderAt_eq_zero.mp (by simpa using h)
    have none : ∀ᶠ x in 𝓝 (0:E), ¬ Projection n f x := by
      filter_upwards [roots hn (af.continuousAt.eventually_ne nz)] with x hx
      rintro ⟨u,e,p⟩
      exact hx u e p
    refine ⟨⟨fun _ => 1,analyticAt_const,none.mono (fun _ h => iff_of_false one_ne_zero h)⟩,?_⟩
    intro g g0 _ e
    exact (none.self_of_nhds (e.self_of_nhds.mp g0)).elim
  | succ m ih =>
    intro f af h n hn
    obtain ⟨l,y,g,hl,ay,y0,ag,go,eq⟩ := factor _ af m h
    have p := Nat.mul_pos hl hn
    have A : Resolved (Graph (l*n) y) := by
      obtain ⟨q,aq,hq⟩ := equation _ p y ay
      exact ⟨⟨q,aq,Eventually.of_forall hq⟩,fun w _ _ e => graph _ p y ay y0 w e⟩
    apply split A (ih _ ag go _ p)
    filter_upwards [roots p eq] with x hx
    constructor
    · rintro ⟨u,hu,fx⟩
      obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq u hl
      have e : v^(l*n) = x.1 := by rw [pow_mul,hv,hu]
      have r := hx v e
      change f (v^l,x.2) = (x.2-y v) * g (v,x.2) at r
      rw [hv,fx,eq_comm,mul_eq_zero,sub_eq_zero] at r
      exact r.imp (fun a => ⟨v,Prod.ext e.symm a⟩) (fun a => ⟨v,e,a⟩)
    · rintro (⟨v,e⟩|⟨v,e,hg⟩)
      · have j : v^(l*n) = x.1 := congrArg Prod.fst e.symm
        refine ⟨v^l,by rw [← pow_mul,j],?_⟩
        have r := hx v j
        change f (v^l,x.2) = (x.2-y v) * g (v,x.2) at r
        rw [r,show x.2 = y v from congrArg Prod.snd e,sub_self,zero_mul]
      · refine ⟨v^l,by rw [← pow_mul,e],?_⟩
        have r := hx v e
        change f (v^l,x.2) = (x.2-y v) * g (v,x.2) at r
        rw [r,hg,mul_zero]

end Frontier.RudolphClassical6Projection
end
