module

public import Frontier.RudolphAmbientArc.Statements
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientArc

open Frontier.RudolphAmbient Frontier.RudolphAmbientMove Frontier.RudolphAmbientPatch

private def normalize (x y : E) : E := Real.sqrt (radiusSq x / radiusSq y) • y

private lemma norm_id (x : E) : normalize x x = x := by
  by_cases h : radiusSq x = 0
  · have a := normSq_nonneg x.1
    have b := normSq_nonneg x.2
    unfold radiusSq at h
    have z : x = 0 := Prod.ext (normSq_eq_zero.mp (by linarith))
      (normSq_eq_zero.mp (by linarith))
    simp [normalize,z]
  · simp [normalize,div_self h]

private lemma norm_rad {x y : E} (hx : 0 < radiusSq x) (hy : 0 < radiusSq y) :
    radiusSq (normalize x y) = radiusSq x := by
  have smul (r : ℝ) : radiusSq (r • y) = r^2 * radiusSq y := by
    simp only [radiusSq,Prod.smul_fst,Prod.smul_snd,normSq_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_add]
  rw [normalize,smul,Real.sq_sqrt (div_pos hx hy).le,div_mul_cancel₀ _ hy.ne']


open scoped Manifold
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
private lemma glue (t : X → Set Y) (ht : ∀ x, Convex ℝ (t x))
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∃ f : X → Y, ContDiffOn ℝ ∞ f U ∧ ∀ y ∈ U, f y ∈ t y) :
    ∃ f : X → Y, ContDiff ℝ ∞ f ∧ ∀ x, f x ∈ t x := by
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,X) (n := ⊤) ht
    (fun x => by
      obtain ⟨U,hU,f,fs,ft⟩ := h x
      exact ⟨U,hU,f,contMDiffOn_iff_contDiffOn.mpr fs,ft⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,hg⟩

private lemma extend {u : ℝ × E} {H : ℝ × E → E} (hu : u.2 ∈ sphere3)
    (s : ∀ᶠ p in 𝓝 u, ContDiffAt ℝ ∞ H p) :
    ∃ P : Timed, ContDiff ℝ ∞ P ∧ (∀ t x, radiusSq x ≤ 1/2 → P (t,x) = 0) ∧
      P =ᶠ[𝓝 u] H := by
  have z : radiusSq u.2 = 1 := hu
  have nb := s.and ((rsmooth.continuous.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds (show 1/2 < radiusSq u.2 by rw [z]; norm_num)))
  obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (eventually_eventually_nhds.mpr nb)
  let K := Metric.closedBall u r
  let t := fun p : ℝ × E => {v : E | (p ∈ K → v = H p) ∧ (radiusSq p.2 ≤ 1/2 → v = 0)}
  have cv (p) : Convex ℝ (t p) := by
    intro a ha b hb m n _ _ eq
    constructor
    · intro h
      rw [ha.1 h,hb.1 h,← add_smul,eq,one_smul]
    · intro h
      rw [ha.2 h,hb.2 h,smul_zero,smul_zero,add_zero]
  obtain ⟨P,ps,hP⟩ := glue t cv (by
    intro p
    by_cases hp : p ∈ K
    · have inK := sub hp
      -- Work in the interior of a larger smoothness set.
      have q : ∀ᶠ v in 𝓝 p, ContDiffAt ℝ ∞ H v ∧ 1/2 < radiusSq v.2 := inK
      obtain ⟨V,v,op,mem⟩ := mem_nhds_iff.mp q
      exact ⟨V,op.mem_nhds mem,H,fun _ h => (v h).1.contDiffWithinAt,
        fun _ h => ⟨fun _ => rfl,fun le => ((v h).2.not_ge le).elim⟩⟩
    · exact ⟨Kᶜ,Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp,
        fun _ => 0,contDiffOn_const,fun _ hc => ⟨fun h => (hc h).elim,fun _ => rfl⟩⟩)
  refine ⟨P,ps,fun t x h => (hP (t,x)).2 h,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds u rp] with p hp
  exact (hP p).1 hp

private lemma shift (P : Timed) (ps : ContDiff ℝ ∞ P)
    (still : ∀ t x, radiusSq x ≤ 1/2 → P (t,x) = 0) (t : ℝ) :
    ∀ᶠ u in 𝓝 t, ∃ F G, Move F G ∧ ∀ x : E,
      F (1,x) = normalize x (x + (P (u,x) - P (t,x))) := by
  let Y := fun p : ℝ × E => p.2 + (P p - P (t,p.2))
  have ys : ContDiff ℝ ∞ Y := contDiff_snd.add
    (ps.sub (ps.comp (contDiff_const.prodMk contDiff_snd)))
  have yfix (x) : Y (t,x) = x := by simp [Y]
  let F := fun p : ℝ × E => normalize p.2 (Y p)
  have fix (x) : F (t,x) = x := by simp [F,yfix,norm_id]
  have germ (x) (_hx : x ∈ ball4) :
      ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞ F p ∧ radiusSq (F p) = radiusSq p.2 := by
    by_cases z : radiusSq x < 1/2
    · have near : ∀ᶠ p in 𝓝 (t,x), F p = p.2 := by
        filter_upwards [(rsmooth.continuous.comp continuous_snd).continuousAt.eventually
          (gt_mem_nhds z)] with p hp
        change radiusSq p.2 < 1/2 at hp
        have y : Y p = p.2 := by
          dsimp only [Y]
          rw [still _ _ hp.le,still _ _ hp.le,sub_self,add_zero]
        unfold F
        rw [y,norm_id]
      filter_upwards [eventually_eventually_nhds.mpr near] with p hp
      exact ⟨contDiffAt_snd.congr_of_eventuallyEq hp,congrArg radiusSq hp.self_of_nhds⟩
    · have r : 0 < radiusSq x := by linarith
      have q : 0 < radiusSq (Y (t,x)) := by rw [yfix]; exact r
      filter_upwards [(rsmooth.continuous.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds r),(rsmooth.continuous.comp ys.continuous).continuousAt.eventually
        (lt_mem_nhds q)] with p hx hy
      change 0 < radiusSq p.2 at hx
      change 0 < radiusSq (Y p) at hy
      have a := (rsmooth.comp contDiff_snd).contDiffAt (x := p)
      have b := (rsmooth.comp ys).contDiffAt (x := p)
      exact ⟨((a.div b hy.ne').sqrt (div_pos hx hy).ne').smul ys.contDiffAt,norm_rad hx hy⟩
  obtain ⟨G,hg⟩ := window t F fix germ
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp hg
  filter_upwards [Metric.ball_mem_nhds t rp] with u hu
  let σ := fun v : ℝ => t + v • (u-t)
  obtain ⟨β,sβ,rβ,sup,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_ball (x := (1:ℝ)) (ε := 1)) (isClosed_singleton (x := (1:ℝ)))
    (singleton_subset_iff.mpr (Metric.mem_ball_self zero_lt_one))
  let τ := σ ∘ β
  have st : ContDiff ℝ ∞ τ := contDiff_const.add (sβ.smul contDiff_const)
  have all (s) : Side F G (τ s) ∧ Side G F (τ s) :=
    sub ((convex_ball t r).add_smul_sub_mem (Metric.mem_ball_self rp) hu (rβ (mem_range_self s)))
  have z : β 0 = 0 := by
    by_contra bad
    have g : 0 ∈ Function.support β := bad
    rw [sup] at g
    norm_num [Metric.mem_ball] at g
  refine ⟨fun p => F (τ p.1,p.2),fun p => G (τ p.1,p.2),
    ⟨fun s => ⟨side_clock st (all s).1,side_clock st (all s).2⟩,?_⟩,?_⟩
  · intro x _
    change F (τ 0,x) = x
    simpa [τ,σ,z] using fix x
  · intro x
    have b := (one 1).mp rfl
    simp only [τ,Function.comp_apply,σ,b,one_smul,add_sub_cancel]
    rfl

private lemma reader {a : ℝ → E} (h : Germ a) :
    ∃ r : E → ℝ, (∀ᶠ y in 𝓝 (a 0), ContDiffAt ℝ ∞ r y) ∧
      ∀ᶠ s in 𝓝 (0:ℝ), r (a s) = s := by
  obtain ⟨L,_,hl⟩ := exists_dual_vector ℝ (deriv a 0) (norm_ne_zero_iff.mpr h.2)
  have hg := (h.1.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
  have d := L.hasFDerivAt.comp_hasDerivAt 0 hg
  have inj : Function.Injective (fderiv ℝ (L ∘ a) 0) := by
    rw [d.hasFDerivAt.fderiv]
    intro v w he
    change v • L (deriv a 0) = w • L (deriv a 0) at he
    exact smul_left_injective ℝ (hl.symm ▸ norm_ne_zero_iff.mpr h.2) he
  obtain ⟨e,sub,ef,_,s⟩ := chart rfl isCompact_singleton (injOn_singleton (L ∘ a) 0)
    (by rintro _ rfl; exact ⟨h.1.mono (fun y hy =>
      L.contDiff.contDiffAt.comp y hy.1),inj⟩)
  have m := sub (mem_singleton 0)
  refine ⟨e.symm ∘ L,?_,?_⟩
  · have q := e.map_source m
    rw [ef] at q
    filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds q)]
      with p hp
    exact (s.contDiffAt (e.open_target.mem_nhds hp)).comp p L.contDiff.contDiffAt
  · filter_upwards [e.open_source.mem_nhds m] with y hy
    have q := e.left_inv hy
    rw [ef] at q
    exact q

private lemma trans {a b c} (h : ArcMove a b) (j : ArcMove b c) : ArcMove a c := by
  obtain ⟨F,G,m,hf⟩ := h
  obtain ⟨A,B,n,ha⟩ := j
  refine ⟨_,_,move_comp m n,?_⟩
  filter_upwards [hf,ha] with s hs ht
  change A (1,F (1,a s)) = c s
  rw [hs,ht]

private lemma rev {a b} (h : Germ a) (m : ArcMove a b) : ArcMove b a := by
  obtain ⟨F,G,p,hf⟩ := m
  refine ⟨_,_,reverse p,?_⟩
  filter_upwards [h.1,hf] with s hs ht
  rw [← ht,undo (p.1 1).1 (le_of_eq hs.2)]

theorem arc : Arc_Stmt := by
  intro H h
  let a := fun t s => H (t,s)
  have g (t) (ht : t ∈ J) : Germ (a t) := by
    refine ⟨?_,(h t ht).2⟩
    have c : ContinuousAt (fun s : ℝ => (t,s)) 0 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [c.eventually (h t ht).1] with s hs
    exact ⟨hs.1.comp s (contDiffAt_const.prodMk contDiffAt_id),hs.2⟩
  have c : IsPreconnected J := isPreconnected_Icc
  refine c.induction₂ (fun t u => ArcMove (a t) (a u)) ?_
    (fun _ _ _ _ _ _ => trans) (fun t _ ht _ => rev (g t ht)) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
  intro t ht
  obtain ⟨r,rs,rx⟩ := reader (g t ht)
  let f := fun p : ℝ × E => (p.1,r p.2)
  have fc : ContinuousAt f (t,a t 0) :=
    continuousAt_fst.prodMk (rs.self_of_nhds.continuousAt.comp_of_eq continuousAt_snd rfl)
  have eq : f (t,a t 0) = (t,0) := Prod.ext rfl rx.self_of_nhds
  have s : ∀ᶠ p in 𝓝 (t,a t 0), ContDiffAt ℝ ∞ (H ∘ f) p := by
    have ev := (h t ht).1
    rw [← eq] at ev
    filter_upwards [fc.eventually ev,continuousAt_snd.eventually rs] with p hp hq
    exact hp.1.comp p (contDiffAt_fst.prodMk (hq.comp p contDiffAt_snd))
  obtain ⟨P,ps,still,ag⟩ := extend (g t ht).1.self_of_nhds.2 s
  have ca : ContinuousAt (a t) 0 := (g t ht).1.self_of_nhds.1.continuousAt
  have cc : ContinuousAt (fun p : ℝ × ℝ => (p.1,a t p.2)) (t,0) :=
    continuousAt_fst.prodMk (ca.comp_of_eq continuousAt_snd rfl)
  have local_eq : ∀ᶠ p in 𝓝 (t,(0:ℝ)), P (p.1,a t p.2) = a p.1 p.2 := by
    filter_upwards [cc.eventually ag,continuousAt_snd.eventually rx] with p hp hr
    change P (p.1,a t p.2) = H (p.1,r (a t p.2)) at hp
    rw [hr] at hp
    exact hp
  obtain ⟨V,hv,W,hw,sub⟩ := mem_nhds_prod_iff.mp local_eq
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hv,
    mem_nhdsWithin_of_mem_nhds (shift P ps still t)] with u hu vu liftu
  obtain ⟨F,G,m,l⟩ := liftu
  refine ⟨F,G,m,?_⟩
  filter_upwards [hw,(g t ht).1,(g u hu).1] with w ww wt wu
  have e (b) (vb : b ∈ V) : P (b,a t w) = a b w := sub (show (b,w) ∈ V ×ˢ W from ⟨vb,ww⟩)
  rw [l,e u vu,e t (mem_of_mem_nhds hv),add_sub_cancel,normalize,
    show radiusSq (a t w) = 1 from wt.2,show radiusSq (a u w) = 1 from wu.2]
  simp

private def unit (x : E) := (Real.sqrt (radiusSq x))⁻¹ • x

private lemma unit_mem (x : E) (h : 0 < radiusSq x) : unit x ∈ sphere3 := by
  change radiusSq ((Real.sqrt (radiusSq x))⁻¹ • x) = 1
  have smul (r : ℝ) : radiusSq (r • x) = r^2 * radiusSq x := by
    simp only [radiusSq,Prod.smul_fst,Prod.smul_snd,normSq_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_add]
  rw [smul,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

private lemma unit_smooth (x : E) (h : 0 < radiusSq x) : ContDiffAt ℝ ∞ unit x :=
  ((rsmooth.contDiffAt.sqrt h.ne').inv (Real.sqrt_pos.mpr h).ne').smul contDiffAt_id

private lemma unit_eq {x : E} (h : x ∈ sphere3) : unit x = x := by
  simp [unit,show radiusSq x = 1 from h]

private lemma norm_deriv {a : ℝ → E} {v : E} (h : HasDerivAt a v 0)
    (m : a 0 ∈ sphere3) (d : fderiv ℝ radiusSq (a 0) v = 0) :
    HasDerivAt (unit ∘ a) v 0 := by
  have da := (rsmooth.differentiable (by simp) (a 0)).hasFDerivAt.comp_hasDerivAt 0 h
  rw [d] at da
  have hr : (radiusSq ∘ a) 0 = 1 := m
  have u := (HasDerivAt.inv (da.sqrt (by rw [hr]; exact one_ne_zero))
    (by rw [hr,Real.sqrt_one]; exact one_ne_zero)).smul h
  simpa only [hr,Real.sqrt_one,zero_div,neg_zero,zero_smul,add_zero,
    Pi.inv_apply,inv_one,one_smul] using! u

private lemma orthog {a : ℝ → E} (h : Germ a) :
    fderiv ℝ radiusSq (a 0) (deriv a 0) = 0 := by
  have d := (h.1.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
  have q := (rsmooth.differentiable (by simp) (a 0)).hasFDerivAt.comp_hasDerivAt 0 d
  exact q.unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
    (h.1.mono (fun _ hs => hs.2)))

private lemma via {a b : ℝ → E} (ha : Germ a) (hb : Germ b) (e : a 0 = b 0)
    (v : ∀ t : ℝ, (1-t) • deriv a 0 + t • deriv b 0 ≠ 0) : ArcMove a b := by
  let f := fun p : ℝ × ℝ => (1-p.1) • a p.2 + p.1 • b p.2
  have f0 (t : ℝ) : f (t,0) = a 0 := by
    dsimp only [f]
    rw [← e,← add_smul,sub_add_cancel,one_smul]
  have smooth_f (t : ℝ) : ∀ᶠ p in 𝓝 (t,(0:ℝ)), ContDiffAt ℝ ∞ f p := by
    filter_upwards [continuousAt_snd.eventually ha.1,continuousAt_snd.eventually hb.1]
      with p h j
    exact ((contDiffAt_const.sub contDiffAt_fst).smul (h.1.comp p contDiffAt_snd)).add
      (contDiffAt_fst.smul (j.1.comp p contDiffAt_snd))
  have p : ∀ t ∈ J, (∀ᶠ w in 𝓝 (t,(0 : ℝ)), ContDiffAt ℝ ∞ (unit ∘ f) w ∧
      unit (f w) ∈ sphere3) ∧ deriv (fun s => unit (f (t,s))) 0 ≠ 0 := by
    intro t _
    have sph : f (t,0) ∈ sphere3 := (f0 t).symm ▸ ha.1.self_of_nhds.2
    constructor
    · have q := rsmooth.continuous.continuousAt.comp (smooth_f t).self_of_nhds.continuousAt
      have r : 0 < radiusSq (f (t,0)) := by rw [show radiusSq _ = 1 from sph]; exact zero_lt_one
      filter_upwards [smooth_f t,q.eventually (lt_mem_nhds r)] with w sw hw
      exact ⟨(unit_smooth _ hw).comp w sw,unit_mem _ hw⟩
    · have ad := (ha.1.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
      have bd := (hb.1.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
      have df : HasDerivAt (fun s => f (t,s)) ((1-t) • deriv a 0 + t • deriv b 0) 0 :=
        (ad.const_smul (1-t)).add (bd.const_smul t)
      have q := norm_deriv df sph (by
        rw [f0,map_add,map_smul,map_smul,orthog ha,e,orthog hb,smul_zero,smul_zero,add_zero])
      exact q.deriv.symm ▸ v t
  obtain ⟨F,G,m,h⟩ := arc (unit ∘ f) p
  refine ⟨F,G,m,?_⟩
  filter_upwards [h,ha.1,hb.1] with s hs as bs
  simpa [f,unit_eq as.2,unit_eq bs.2] using hs

theorem same : Same_Stmt := by
  intro a b ha hb e
  obtain ⟨L,_,le⟩ := exists_dual_vector ℝ (deriv a 0) (norm_ne_zero_iff.mpr ha.2)
  obtain ⟨M,_,me⟩ := exists_dual_vector ℝ (deriv b 0) (norm_ne_zero_iff.mpr hb.2)
  let A := (fderiv ℝ radiusSq (a 0)).prod (L.prod M)
  obtain ⟨v,hv,nv⟩ := A.toLinearMap.ker.ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (by simp [Module.finrank_prod,E]))
  have ev : (fderiv ℝ radiusSq (a 0) v,L v,M v) = 0 := hv
  have dv := congrArg Prod.fst ev
  have lv := congrArg (Prod.fst ∘ Prod.snd) ev
  have mv := congrArg (Prod.snd ∘ Prod.snd) ev
  change fderiv ℝ radiusSq (a 0) v = 0 at dv
  change L v = 0 at lv
  change M v = 0 at mv
  let f : ℝ → E := fun s => a 0 + s • v
  have f0 : f 0 = a 0 := by simp [f]
  have fs : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_id.smul contDiff_const)
  have fd : HasDerivAt f v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (a 0)
  have p : f 0 ∈ sphere3 := f0.symm ▸ ha.1.self_of_nhds.2
  have dc := (norm_deriv fd p (by rw [f0,dv])).deriv
  have gc : Germ (unit ∘ f) := by
    refine ⟨?_,dc.symm ▸ nv⟩
    have r : 0 < radiusSq (f 0) := by rw [show radiusSq _ = 1 from p]; exact zero_lt_one
    filter_upwards [(rsmooth.continuous.comp fs.continuous).continuousAt.eventually
      (lt_mem_nhds r)] with w hw
    exact ⟨(unit_smooth _ hw).comp w fs.contDiffAt,unit_mem _ hw⟩
  have base : (unit ∘ f) 0 = a 0 := (unit_eq p).trans f0
  have non (D : E →L[ℝ] ℝ) (u : E) (h : D u ≠ 0) (z : D v = 0) (t : ℝ) :
      (1-t) • u + t • v ≠ 0 := by
    intro eq
    have zz := congrArg D eq
    rw [map_add,map_smul,map_smul,z,smul_zero,add_zero,map_zero,smul_eq_mul] at zz
    have et := (sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_right h)).symm
    simp [et,nv] at eq
  refine trans (via ha gc base.symm ?_) (rev hb (via hb gc (base.trans e).symm ?_))
  · rw [dc]
    exact non L _ (by rw [le]; exact norm_ne_zero_iff.mpr ha.2) lv
  · rw [dc]
    exact non M _ (by rw [me]; exact norm_ne_zero_iff.mpr hb.2) mv

end Frontier.RudolphAmbientArc
end
