module

public import Frontier.RudolphClassical6Links.Statements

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

namespace Frontier.RudolphClassical6Links
open Frontier.RudolphClassical6Projection Frontier.RudolphClassical6Branch
  Frontier.RudolphAmbientOriented Frontier.RudolphOrientedLink

private lemma small {P : E → Prop} (p : ∀ᶠ x in 𝓝 (0:E), P x) :
    ∃ δ > (0:ℝ), ∀ x, radiusSq x < δ^2 → P x := by
  obtain ⟨δ,hδ,f⟩ := Metric.eventually_nhds_iff.mp p
  refine ⟨δ,hδ,fun x hx => f ?_⟩
  rw [dist_zero_right,Prod.norm_def]
  change normSq x.1 + normSq x.2 < δ^2 at hx
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hx
  exact max_lt (by nlinarith [sq_nonneg ‖x.2‖]) (by nlinarith [sq_nonneg ‖x.1‖])

private lemma exists_small (f : Curve) : ∃ k, Small f.val k := by
  obtain ⟨P,hP⟩ := (RudolphClassical6Branch.param f.val f.property.1).mp f.property.2
  obtain ⟨U,m,b,c,rot,G,_⟩ := align _ _ hP
  obtain ⟨a,y,r,ε,n,hε,hz⟩ := RudolphSmoothGerm.normalize _ _ _ _ G
  obtain ⟨ts,_,_,δ,p,links⟩ := RudolphSmoothPositive.links m a y r n _ ε hε hz
  obtain ⟨build,h⟩ := RudolphSmoothIdentify.classify
  let code := RudolphSmoothDetour.code ts
  obtain ⟨l,_,hl⟩ := links (δ/2) ⟨half_pos p,half_lt_self p⟩
  have kn := (h _ _ hl).1
  obtain ⟨γ,j,reg⟩ := small f.property.1.2.2
  refine ⟨build code,kn,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds j)] with s sp sδ sγ
  change 0 < s at sp
  have agree (l) : PositiveLink f.val s l ↔ BoundaryLink f.val s l := by
    apply RudolphOrientedLink.link _ _ _ sp
    intro x hx fx
    have b := reg x (hx.trans_lt (pow_lt_pow_left₀ sγ sp.le (by decide)))
    refine ⟨b.1,b.2 fx ?_⟩
    intro eq
    rw [eq,show radiusSq 0 = 0 by simp [radiusSq]] at hx
    exact (pow_pos sp 2).ne hx
  obtain ⟨w,hw,model⟩ := links s ⟨sp,sδ⟩
  have back : ∀ x, radiusSq (U.symm x) = radiusSq x := fun x =>
    (rot.1 (U.symm x)).symm.trans (congrArg radiusSq (U.apply_symm_apply x))
  have H := RudolphSmoothUnitary.preserve U.symm back _ s w hw
  have e : (f.val ∘ U.symm) ∘ U.symm.symm = f.val := by funext x; simp
  rw [e] at H
  refine ⟨⟨_,(agree _).mp H⟩,agree,?_⟩
  intro k hk
  have pos := (agree _).mpr hk
  have lifted := rot.2.2 _ s k pos
  have tr := RudolphSmoothReparam.track _ _ _ _ sp lifted hw
  exact (sphere_iff _ _ hk.1 kn).mp (.trans _ _ _
    (.rel _ _ (rot.2.1 _ hk.1)) (.trans _ _ _ (.rel _ _ tr) (h _ _ model).2.1))

theorem existence : Existence_Stmt := by
  choose L h using exists_small
  exact ⟨L,h⟩

theorem unique : Unique_Stmt := by
  intro f g k l a b near
  obtain ⟨δ,hδ,e⟩ := small near
  have p : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,⟨⟨x,hx⟩,u,v⟩,⟨_,i,j⟩,rp,rδ⟩ :=
    (a.2.and (b.2.and (p.and ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds)))).exists
  have h := (u x).mpr hx
  have g' : PositiveLink g r x := by
    refine ⟨h.1,?_,h.2.2⟩
    rw [h.2.1]
    ext y
    change (radiusSq y = r^2 ∧ _) ↔ (radiusSq y = r^2 ∧ _)
    exact and_congr_right fun hy => e y (hy.trans_lt (pow_lt_pow_left₀ rδ rp.le (by decide)))
  have xk := (sphere_iff _ _ h.1 a.1).mpr (v _ hx)
  have xl := (sphere_iff _ _ h.1 b.1).mpr (j _ ((i x).mp g'))
  exact (sphere_iff _ _ a.1 b.1).mp (.trans _ _ _ (.symm _ _ xk) xl)

theorem recognition : Recognition_Stmt := by
  intro L h k
  constructor
  · rintro ⟨hk,f,ε,p,z,d,a,b⟩
    have t : radiusSq 0 < ε^2 := by simpa [radiusSq] using pow_pos p 2
    have s : Singular f := by
      refine ⟨z,d,?_⟩
      filter_upwards [RudolphAmbientPatch.rsmooth.continuous.continuousAt.eventually
        (gt_mem_nhds t)] with x hx
      exact a x hx
    have pr : PrimeZero f := by
      apply (full _ s).mpr
      refine ⟨ε,p,?_⟩
      intro r hr
      obtain ⟨l,hl,_⟩ := b r hr
      exact ⟨_,hl⟩
    let F : Curve := ⟨f,s,pr⟩
    refine ⟨hk,F,?_⟩
    have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r,⟨_,j,l⟩,rp,lt⟩ := ((h F).2.and
      (pos.and ((eventually_lt_nhds p).filter_mono nhdsWithin_le_nhds))).exists
    obtain ⟨w,q,u⟩ := b r ⟨rp,lt⟩
    have iso := (sphere_iff _ _ q.1 (h F).1).mpr (l w ((j w).mp q))
    exact (sphere_iff _ _ (h F).1 hk).mp (.trans _ _ _ (.symm _ _ iso) u)
  · rintro ⟨hk,f,v⟩
    obtain ⟨δ,p,e⟩ := small f.property.1.2.2
    obtain ⟨ε,j,b⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h f).2)
    refine ⟨hk,f.val,min δ ε,lt_min p j,f.property.1.1,f.property.1.2.1,?_,?_⟩
    · intro x hx
      exact e x (hx.trans_le (pow_le_pow_left₀ (lt_min p j).le (min_le_left _ _) 2))
    · intro r hr
      obtain ⟨⟨w,q⟩,a,t⟩ := b (y := r) (by
        rw [dist_zero_right,Real.norm_of_nonneg hr.1.le]
        exact (lt_min_iff.mp hr.2).2) hr.1
      exact ⟨w,(a w).mpr q,.trans _ _ _ ((sphere_iff _ _ q.1 (h f).1).mpr (t w q))
        ((sphere_iff _ _ (h f).1 hk).mpr v)⟩

end Frontier.RudolphClassical6Links
end
