module

public import Frontier.RudolphAmbientMove.Statements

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

namespace Frontier.RudolphAmbientMove

open Frontier.RudolphAmbientPatch

theorem compact : IsCompact ball4 := by
  have cl : IsClosed ball4 := isClosed_le rsmooth.continuous continuous_const
  apply (isCompact_closedBall (0:E) 1).of_isClosed_subset cl
  intro x hx
  change normSq x.1 + normSq x.2 ≤ 1 at hx
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hx
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le (by nlinarith [sq_nonneg ‖x.2‖]) (by nlinarith [sq_nonneg ‖x.1‖])

private lemma triangular (t : ℝ) (F : Timed) (hf : ∀ x, F (t,x) = x) (x : E)
    (sm : ContDiffAt ℝ ∞ F (t,x)) :
    Function.Injective (fderiv ℝ (fun p => (p.1,F p)) (t,x)) := by
  have h := (sm.differentiableAt (by simp)).hasFDerivAt
  have hj := (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have d : ∀ v, fderiv ℝ F (t,x) (0,v) = v := by
    intro v
    have cv : HasFDerivAt (F ∘ fun a => (t,a)) (ContinuousLinearMap.id ℝ E) x := by
      rw [show (F ∘ fun a => (t,a)) = id from funext hf]
      exact hasFDerivAt_id _
    exact DFunLike.congr_fun ((h.comp x hj).unique cv) v
  have hg := hasFDerivAt_fst.prodMk h
  rw [hg.fderiv]
  intro a b ab
  have af := congrArg Prod.fst ab
  have aa : (a-b).1 = 0 := sub_eq_zero.mpr af
  have bb : fderiv ℝ F (t,x) (a-b) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg Prod.snd ab
  have eq : (0,(a-b).2) = a-b := Prod.ext aa.symm rfl
  have e := d (a-b).2
  rw [eq,bb] at e
  exact sub_eq_zero.mp (Prod.ext aa e.symm)

theorem window : Window_Stmt := by
  intro t F ht hf
  let K := ({t} : Set ℝ) ×ˢ ball4
  let f := fun p : ℝ × E => (p.1,F p)
  have fix (x : E) : f (t,x) = (t,x) := Prod.ext rfl (ht x)
  have hi : InjOn f K := by
    rintro ⟨s,x⟩ ⟨hs,_⟩ ⟨u,y⟩ ⟨hu,_⟩
    change s = t at hs
    change u = t at hu
    subst s u
    rw [fix,fix]
    exact id
  obtain ⟨e,sub,ef,_,eg⟩ := chart rfl (isCompact_singleton.prod compact) hi (by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    change s = t at hs
    subst s
    exact ⟨(hf x hx).mono (fun _ h => contDiffAt_fst.prodMk h.1),
      triangular t F ht x (hf x hx).self_of_nhds.1⟩)
  let G := fun p => (e.symm p).2
  have fr (x) (hx : x ∈ ball4) :
      ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞ F p ∧ radiusSq (F p) = radiusSq p.2 ∧ G (p.1,F p) = p.2 := by
    filter_upwards [hf x hx,e.open_source.mem_nhds (sub ⟨rfl,hx⟩)] with p h m
    refine ⟨h.1,h.2,?_⟩
    have h0 := e.left_inv m
    rw [ef] at h0
    exact congrArg Prod.snd h0
  have br (x) (hx : x ∈ ball4) :
      ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞ G p ∧ radiusSq (G p) = radiusSq p.2 ∧ F (p.1,G p) = p.2 := by
    have s := sub (show (t,x) ∈ K from ⟨rfl,hx⟩)
    have eq : e (t,x) = (t,x) := by rw [ef,fix]
    have m := e.map_source s
    have a := e.left_inv s
    rw [eq] at m a
    have ev := (e.symm.continuousAt m).eventually (a.symm ▸ hf x hx :
      ∀ᶠ p in 𝓝 (e.symm (t,x)), ContDiffAt ℝ ∞ F p ∧ radiusSq (F p) = radiusSq p.2)
    filter_upwards [e.open_target.mem_nhds m,ev] with p hp h
    have q := e.right_inv hp
    rw [ef] at q
    have q₁ := congrArg Prod.fst q
    change (e.symm p).1 = p.1 at q₁
    have q₂ : F (e.symm p) = p.2 := congrArg Prod.snd q
    refine ⟨(eg.contDiffAt (e.open_target.mem_nhds hp)).snd,h.2.symm.trans
      (congrArg radiusSq q₂),?_⟩
    exact (congrArg F (show (p.1,G p) = e.symm p from Prod.ext q₁.symm rfl)).trans q₂
  refine ⟨G,?_⟩
  have a : ∀ᶠ s in 𝓝 t, Side F G s :=
    compact.eventually_forall_of_forall_eventually (fun x hx => eventually_eventually_nhds.mpr (fr x hx))
  have b : ∀ᶠ s in 𝓝 t, Side G F s :=
    compact.eventually_forall_of_forall_eventually (fun x hx => eventually_eventually_nhds.mpr (br x hx))
  exact a.and b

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

theorem side_clock {F G : Timed} {σ : ℝ → ℝ} {s : ℝ} (hσ : ContDiff ℝ ∞ σ)
    (h : Side F G (σ s)) :
    Side (fun p => F (σ p.1,p.2)) (fun p => G (σ p.1,p.2)) s := by
  let m := fun p : ℝ × E => (σ p.1,p.2)
  have sm : ContDiff ℝ ∞ m := (hσ.comp contDiff_fst).prodMk contDiff_snd
  intro x hx
  filter_upwards [sm.continuous.continuousAt.eventually (h x hx)] with p hp
  exact ⟨hp.1.comp p sm.contDiffAt,hp.2⟩

private lemma clock {t : ℝ} {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 t, P s) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s, P (σ s)) ∧ ∀ᶠ s in 𝓝 t, σ s = s := by
  obtain ⟨r,rp,hr⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨β,sβ,rβ,sup,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_ball (x := t) (ε := r)) (Metric.isClosed_closedBall (x := t) (ε := r/2))
    (Metric.closedBall_subset_ball (half_lt_self rp))
  refine ⟨fun s => t + β s • (s-t),contDiff_const.add
    (sβ.smul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro s
    by_cases b : β s = 0
    · simpa [b] using h.self_of_nhds
    · have m : s ∈ Function.support β := b
      rw [sup] at m
      exact hr ((convex_ball t r).add_smul_sub_mem (Metric.mem_ball_self rp) m
        (rβ (mem_range_self s)))
  · filter_upwards [Metric.closedBall_mem_nhds t (half_pos rp)] with s hs
    rw [(one s).mp hs,one_smul,add_sub_cancel]

theorem lift : Lift_Stmt := by
  intro H sm kh t ht
  obtain ⟨P,ps,agree,still⟩ := patch _ (kh t ht) H sm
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
  obtain ⟨σ,hs,hσ,es⟩ := clock hg
  refine ⟨fun p => F (σ p.1,p.2),fun p => G (σ p.1,p.2),
    fun u => ⟨side_clock hs (hσ u).1,side_clock hs (hσ u).2⟩,
    fun x _ => by dsimp only; rw [es.self_of_nhds,fix],?_⟩
  filter_upwards [es] with u eu
  intro hu z hz
  have a : radiusSq (H (t,z)) = 1 := (kh t ht).round hz
  have b : radiusSq (H (u,z)) = 1 := (kh u hu).round hz
  have y : Y (u,H (t,z)) = H (u,z) := by
    dsimp only [Y]
    rw [agree _ hu z hz,agree _ ht z hz,add_sub_cancel]
  dsimp only [F]
  rw [eu,y,normalize,a,b,div_one,Real.sqrt_one,one_smul]

end Frontier.RudolphAmbientMove
end
