module

public import Frontier.RudolphClassical6Germ.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth Frontier.RudolphZZNeat
noncomputable section

namespace Frontier.RudolphClassical6Germ
open Frontier.RudolphAmbientPatch Frontier.RudolphClassical6Ball

private lemma comp {f g h i} (a : Side f g) (b : Side h i) : Side (h ∘ f) (g ∘ i) := by
  refine ⟨b.1.comp a.1,?_,?_⟩
  · intro x hx
    have l := a.2.1 _ hx
    filter_upwards [l,l.self_of_nhds.1.continuousAt.eventually (b.2.1 _ (a.1 hx))]
      with p hp hq
    exact ⟨hq.1.comp p hp.1,(congrArg g hq.2).trans hp.2⟩
  · intro x hx
    filter_upwards [a.2.2 _ hx,b.2.2 _ hx] with p hp hq
    exact (congrArg h hp).trans hq

private lemma trans {a b c} (h : Carries a b) (j : Carries b c) : Carries a c := by
  obtain ⟨f,g,m,hf⟩ := h
  obtain ⟨u,v,n,hu⟩ := j
  exact ⟨_,_,⟨comp m.1 n.1,comp n.2 m.2⟩,(hf.fun_comp u).trans hu⟩

private lemma rev {a b} (h : Germ a) (m : Carries a b) : Carries b a := by
  obtain ⟨f,g,p,hf⟩ := m
  refine ⟨g,f,⟨p.2,p.1⟩,?_⟩
  filter_upwards [hf,h.2.1.self_of_nhds.continuousAt.eventually (p.1.2.1 _ h.1.le)]
    with s hs ht
  exact (congrArg g hs.symm).trans ht.2

private lemma reader {a : Loop} (h : Germ a) :
    ∃ r : E → ℂ, (∀ᶠ y in 𝓝 (a 0), ContDiffAt ℝ ∞ r y) ∧
      ∀ᶠ s in 𝓝 (0:ℂ), r (a s) = s := by
  obtain ⟨l,hl⟩ := (fderiv ℝ a 0).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h.2.2)
  let L := l.toContinuousLinearMap
  have hg := (h.2.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have d := L.hasFDerivAt.comp 0 hg
  have inj : Function.Injective (fderiv ℝ (L ∘ a) 0) := by
    rw [d.fderiv]
    change Function.Injective ⇑(l.comp (fderiv ℝ a 0).toLinearMap)
    rw [hl]
    exact Function.injective_id
  obtain ⟨e,sub,ef,_,s⟩ := chart rfl (isCompact_singleton (x := (0:ℂ)))
    (injOn_singleton (L ∘ a) 0)
    (by rintro _ rfl; exact ⟨h.2.1.mono (fun y hy =>
      L.contDiff.contDiffAt.comp y hy),inj⟩)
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

private lemma extend {u : ℝ × E} {H : ℝ × E → E} (hu : radiusSq u.2 < 1)
    (s : ∀ᶠ p in 𝓝 u, ContDiffAt ℝ ∞ H p) :
    ∃ P : ℝ × E → E, ContDiff ℝ ∞ P ∧
      (∀ t x, x ∈ sphere3 → ∀ᶠ p in 𝓝 (t,x), P p = 0) ∧ P =ᶠ[𝓝 u] H := by
  obtain ⟨c,hc,lt⟩ := exists_between hu
  have nb := s.and ((rsmooth.continuous.comp continuous_snd).continuousAt.eventually
    (gt_mem_nhds hc))
  obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (eventually_eventually_nhds.mpr nb)
  let K := Metric.closedBall u r
  let t := fun p : ℝ × E => {v : E | (p ∈ K → v = H p) ∧ (c ≤ radiusSq p.2 → v = 0)}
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
    · have q : ∀ᶠ v in 𝓝 p, ContDiffAt ℝ ∞ H v ∧ radiusSq v.2 < c := sub hp
      obtain ⟨V,v,op,mem⟩ := mem_nhds_iff.mp q
      exact ⟨V,op.mem_nhds mem,H,fun _ h => (v h).1.contDiffWithinAt,
        fun _ h => ⟨fun _ => rfl,fun le => ((v h).2.not_ge le).elim⟩⟩
    · exact ⟨Kᶜ,Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp,
        fun _ => 0,contDiffOn_const,fun _ hc => ⟨fun h => (hc h).elim,fun _ => rfl⟩⟩)
  refine ⟨P,ps,?_,?_⟩
  · intro v x hx
    have q : c < radiusSq x := lt.trans_eq (Eq.symm hx)
    filter_upwards [(rsmooth.continuous.comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds q)] with p hp
    exact (hP p).2 hp.le
  · filter_upwards [Metric.closedBall_mem_nhds u rp] with p hp
    exact (hP p).1 hp

theorem path : Path_Stmt := by
  intro H h
  let a := fun t s => H (t,s)
  let J := Icc (0:ℝ) 1
  have g (t) (ht : t ∈ J) : Germ (a t) := (h t ht).1
  have c : IsPreconnected J := isPreconnected_Icc
  refine c.induction₂ (fun t u => Carries (a t) (a u)) ?_
    (fun _ _ _ _ _ _ => trans) (fun t _ ht _ => rev (g t ht)) ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩
  intro t ht
  obtain ⟨r,rs,rx⟩ := reader (g t ht)
  let f := fun p : ℝ × E => (p.1,r p.2)
  have fc : ContinuousAt f (t,a t 0) :=
    continuousAt_fst.prodMk (rs.self_of_nhds.continuousAt.comp_of_eq continuousAt_snd rfl)
  have eq : f (t,a t 0) = (t,0) := Prod.ext rfl rx.self_of_nhds
  have s : ∀ᶠ p in 𝓝 (t,a t 0), ContDiffAt ℝ ∞ (H ∘ f) p := by
    have ev := (h t ht).2
    rw [← eq] at ev
    filter_upwards [fc.eventually ev,continuousAt_snd.eventually rs] with p hp hq
    exact hp.comp p (contDiffAt_fst.prodMk (hq.comp p contDiffAt_snd))
  obtain ⟨P,ps,still,ag⟩ := extend (g t ht).1 s
  have ca : ContinuousAt (a t) 0 := (g t ht).2.1.self_of_nhds.continuousAt
  have cc : ContinuousAt (fun p : ℝ × ℂ => (p.1,a t p.2)) (t,0) :=
    continuousAt_fst.prodMk (ca.comp_of_eq continuousAt_snd rfl)
  have local_eq : ∀ᶠ p in 𝓝 (t,(0:ℂ)), P (p.1,a t p.2) = a p.1 p.2 := by
    filter_upwards [cc.eventually ag,continuousAt_snd.eventually rx] with p hp hr
    change P (p.1,a t p.2) = H (p.1,r (a t p.2)) at hp
    rw [hr] at hp
    exact hp
  let F := fun p : ℝ × E => p.2 + (P p - P (t,p.2))
  have fs : ContDiff ℝ ∞ F := contDiff_snd.add
    (ps.sub (ps.comp (contDiff_const.prodMk contDiff_snd)))
  have fix (x) : F (t,x) = x := by simp [F]
  have sf (x) (hx : x ∈ sphere3) : ∀ᶠ p in 𝓝 (t,x), F p = p.2 := by
    have c : ContinuousAt (fun p : ℝ × E => (t,p.2)) (t,x) :=
      continuousAt_const.prodMk continuousAt_snd
    filter_upwards [still t x hx,c.eventually (still t x hx)] with p hp hq
    dsimp only [F]
    rw [hp,hq,sub_self,add_zero]
  obtain ⟨V,hv,W,hw,sub⟩ := mem_nhds_prod_iff.mp local_eq
  filter_upwards [mem_nhdsWithin_of_mem_nhds hv,
    mem_nhdsWithin_of_mem_nhds (shift t F fs fix sf)] with u vu liftu
  obtain ⟨G,m⟩ := liftu
  refine ⟨_,_,m,?_⟩
  filter_upwards [hw] with w ww
  have e (b) (vb : b ∈ V) : P (b,a t w) = a b w := sub (show (b,w) ∈ V ×ˢ W from ⟨vb,ww⟩)
  change F (u,a t w) = a u w
  dsimp only [F]
  rw [e u vu,e t (mem_of_mem_nhds hv),add_sub_cancel]

private lemma avoid (p q : Submodule ℝ E)
    (hp : Module.finrank ℝ p < Module.finrank ℝ E)
    (hq : Module.finrank ℝ q < Module.finrank ℝ E) :
    ∃ u : E, u ∉ p ∧ u ∉ q := by
  obtain ⟨x,hx⟩ := p.exists_of_finrank_lt hp
  obtain ⟨y,hy⟩ := q.exists_of_finrank_lt hq
  have a : x ∉ p := by simpa using hx 1 one_ne_zero
  have b : y ∉ q := by simpa using hy 1 one_ne_zero
  by_cases xb : x ∈ q
  · by_cases ya : y ∈ p
    · exact ⟨x+y,fun he => a (by simpa using p.sub_mem he ya),
        fun he => b (by simpa using q.sub_mem he xb)⟩
    · exact ⟨y,ya,b⟩
  · exact ⟨x,a,xb⟩

private lemma complement (L M : ℂ →L[ℝ] E) :
    ∃ N : ℂ →L[ℝ] E, (∀ z, N z ∈ L.toLinearMap.range → z = 0) ∧
      ∀ z, N z ∈ M.toLinearMap.range → z = 0 := by
  have h (f : ℂ →L[ℝ] E) := f.toLinearMap.finrank_range_le.trans_lt
    (show Module.finrank ℝ ℂ < Module.finrank ℝ E by simp [E,Module.finrank_prod])
  obtain ⟨u,hu,hu'⟩ := avoid _ _ (h L) (h M)
  let Q := fun f : ℂ →L[ℝ] E =>
    f.toLinearMap.coprod ((LinearMap.id (R := ℝ) (M := ℝ)).smulRight u)
  have hq (f) := (Q f).finrank_range_le.trans_lt
    (show Module.finrank ℝ (ℂ × ℝ) < Module.finrank ℝ E by simp [E,Module.finrank_prod])
  obtain ⟨v,hv,hv'⟩ := avoid _ _ (hq L) (hq M)
  let N := reCLM.smulRight u + imCLM.smulRight v
  have ok (f : ℂ →L[ℝ] E) (a : u ∉ f.toLinearMap.range) (b : v ∉ (Q f).range) :
      ∀ z, N z ∈ f.toLinearMap.range → z = 0 := by
    rintro z ⟨w,hw⟩
    change f w = z.re • u + z.im • v at hw
    have h₁ : z.im = 0 := by
      by_contra nz
      apply b
      apply ((Q f).range.smul_mem_iff nz).mp
      refine ⟨(w,-z.re),?_⟩
      change f w + (-z.re) • u = z.im • v
      rw [hw,neg_smul]
      abel
    have h₂ : z.re = 0 := by
      by_contra nz
      apply a
      apply (f.toLinearMap.range.smul_mem_iff nz).mp
      rw [h₁,zero_smul,add_zero] at hw
      exact ⟨w,hw⟩
    exact Complex.ext h₂ h₁
  exact ⟨N,ok L hu hv,ok M hu' hv'⟩

private lemma via {a : Loop} (ha : Germ a) (N : ℂ →L[ℝ] E)
    (hc : ∀ z, N z ∈ (fderiv ℝ a 0).toLinearMap.range → z = 0) :
    Carries a ⇑N := by
  let H := fun p : ℝ × ℂ => (1-p.1) • a p.2 + p.1 • N p.2
  have sm (t : ℝ) : ∀ᶠ p in 𝓝 (t,(0:ℂ)), ContDiffAt ℝ ∞ H p := by
    filter_upwards [continuousAt_snd.eventually ha.2.1] with p h
    exact ((contDiffAt_const.sub contDiffAt_fst).smul (h.comp p contDiffAt_snd)).add
      (contDiffAt_fst.smul (N.contDiff.contDiffAt.comp p contDiffAt_snd))
  have hg (t) (ht : t ∈ Icc (0:ℝ) 1) : Germ (fun z => H (t,z)) := by
    refine ⟨?_,?_,?_⟩
    · have e : H (t,0) = (1-t) • a 0 := by simp [H]
      change radiusSq (H (t,0)) < 1
      rw [e]
      have rad (x : E) (r : ℝ) : radiusSq (r • x) = r^2 * radiusSq x := by
        simp [radiusSq,normSq_eq_norm_sq,mul_pow,sq_abs,mul_add]
      rw [rad]
      apply lt_of_le_of_lt _ ha.1
      exact mul_le_of_le_one_left (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
        (by nlinarith [ht.1,ht.2])
    · have c : ContinuousAt (fun y => (t,y)) (0:ℂ) := continuousAt_const.prodMk continuousAt_id
      filter_upwards [c.eventually (sm t)] with p hp
      exact hp.comp p (contDiffAt_const.prodMk contDiffAt_id)
    · have da := (ha.2.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have df := (da.const_smul (1-t)).add (N.hasFDerivAt.const_smul t)
      change Function.Injective (fderiv ℝ ((1 - t) • a + t • ⇑N) 0)
      rw [df.fderiv]
      intro x y e
      have eq := sub_eq_zero.mpr e
      rw [← map_sub] at eq
      change (1-t) • fderiv ℝ a 0 (x-y) + t • N (x-y) = 0 at eq
      by_cases hz : t = 0
      · simp only [hz,sub_zero,one_smul,zero_smul,add_zero] at eq
        exact sub_eq_zero.mp (ha.2.2 (eq.trans (map_zero _).symm))
      · apply sub_eq_zero.mp
        apply hc
        apply ((fderiv ℝ a 0).toLinearMap.range.smul_mem_iff hz).mp
        refine ⟨(-(1-t)) • (x-y),?_⟩
        change fderiv ℝ a 0 ((-(1-t)) • (x-y)) = _
        rw [map_smul,neg_smul]
        exact (eq_neg_of_add_eq_zero_right eq).symm
  have h := path H (fun t ht => ⟨hg t ht,sm t⟩)
  simpa [H] using h

theorem germ : Germ_Stmt := by
  intro a b ha hb
  obtain ⟨N,s,t⟩ := complement (fderiv ℝ a 0) (fderiv ℝ b 0)
  exact trans (via ha N s) (rev hb (via hb N t))

theorem straight : Straight_Stmt := by
  intro k d h
  obtain ⟨b,hb,eq⟩ := neat k d h
  have z : (0:ℂ) ∈ disk2 := by simp [disk2]
  have gb : Germ b := by
    refine ⟨lt_of_le_of_ne (hb.1.inside z) (fun e =>
      (show (0:ℂ) ∉ circle1 by simp [circle1]) ((hb.1.proper _ z).mp e)),?_,hb.1.immersion _ z⟩
    obtain ⟨U,o,q,s⟩ := hb.1.smooth
    filter_upwards [o.mem_nhds (q z)] with x hx
    exact s.contDiffAt (o.mem_nhds hx)
  have gs : Germ standard := by
    have sm : ContDiff ℝ ∞ standard := contDiff_id.prodMk contDiff_const
    refine ⟨by simp [standard,radiusSq],Eventually.of_forall fun _ => sm.contDiffAt,?_⟩
    have hs := (hasFDerivAt_id (𝕜 := ℝ) (0:ℂ)).prodMk (hasFDerivAt_const (0:ℂ) 0)
    rw [show fderiv ℝ standard 0 = _ from hs.fderiv]
    exact fun _ _ e => congrArg Prod.fst e
  obtain ⟨f,g,m,ag⟩ := germ b standard gb gs
  obtain ⟨s,rim⟩ := disk m k b hb
  exact ⟨_,s,fun z hz => (rim z hz).self_of_nhds.trans (eq z hz),ag⟩

end Frontier.RudolphClassical6Germ
end
