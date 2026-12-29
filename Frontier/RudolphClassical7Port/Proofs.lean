module

public import Frontier.RudolphClassical7Port.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track
namespace Frontier.RudolphClassical7Port

theorem compactJ : IsCompact J := isCompact_Icc

private theorem invert {F : ℝ × E → E} {t : ℝ} {x : E} (hf : ContDiffAt ℝ ∞ F (t,x))
    (h : Function.Injective (fderiv ℝ (fun y => F (t,y)) x)) :
    Function.Injective (fderiv ℝ (fun p => (p.1,F p)) (t,x)) := by
  have d := (hf.differentiableAt (by simp)).hasFDerivAt
  have u := d.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  rw [show fderiv ℝ (fun y => F (t,y)) x = _ from u.fderiv] at h
  rw [(hasFDerivAt_fst.prodMk d).fderiv]
  intro a b e
  have af : a.1 = b.1 := by have q := congrArg Prod.fst e; exact q
  have asd : fderiv ℝ F (t,x) a = fderiv ℝ F (t,x) b := congrArg Prod.snd e
  have eq : ((0:ℝ),a.2-b.2) = a-b := Prod.ext (sub_eq_zero.mpr af).symm rfl
  refine Prod.ext af (sub_eq_zero.mp (h ?_))
  change fderiv ℝ F (t,x) (0,a.2-b.2) = fderiv ℝ F (t,x) (0,0)
  rw [eq,map_sub,asd,sub_self,show ((0:ℝ),(0:E)) = 0 from rfl,map_zero]

theorem window : Window_Stmt := by
  intro H h z hz w a
  let F := tube H w
  let f := fun p : ℝ × E => (p.1,F p)
  let K := J ×ˢ ({standard z} : Set E)
  have inj : InjOn f K := by
    rintro ⟨t,x⟩ ⟨_,(rfl : x = standard z)⟩ ⟨s,y⟩ ⟨_,(rfl : y = standard z)⟩ e
    have q := congrArg Prod.fst e
    exact Prod.ext q rfl
  obtain ⟨e,sub,ef,_,eg⟩ := chart rfl (compactJ.prod isCompact_singleton) inj (by
    rintro ⟨t,x⟩ ⟨ht,(rfl : x = standard z)⟩
    obtain ⟨_,c,_,i⟩ := tubular h w t ht z hz
    exact ⟨c.mono fun _ q => contDiffAt_fst.prodMk q,invert c.self_of_nhds (i (a t ht))⟩)
  have l : ∀ᶠ x in 𝓝 (standard z), ∀ t ∈ J,
      (t,x) ∈ e.source ∧ (∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞ F p) ∧
      (t ∈ J → x ∈ sphere3 → F (t,x) ∈ sphere3) := by
    apply compactJ.eventually_forall_of_forall_eventually
    intro t ht
    have c : ContinuousAt (fun p : E × ℝ => (p.2,p.1)) (standard z,t) :=
      continuousAt_snd.prodMk continuousAt_fst
    filter_upwards [c.eventually (e.open_source.mem_nhds (sub ⟨ht,rfl⟩)),
      c.eventually (eventually_eventually_nhds.mpr (tube_near h w ht hz))] with p hp q
    exact ⟨hp,q.mono fun _ v => v.1,q.self_of_nhds.2⟩
  obtain ⟨U,m,op,b⟩ := mem_nhds_iff.mp l
  refine ⟨U,op.mem_nhds b,fun t ht => ⟨?_,?_⟩⟩
  · intro x hx y hy eq
    have q : e (t,x) = e (t,y) := by rw [ef]; exact Prod.ext rfl eq
    exact congrArg Prod.snd (e.injOn (m hx t ht).1 (m hy t ht).1 q)
  intro x hx
  obtain ⟨u,s,r⟩ := m hx t ht
  refine ⟨s,?_,r ht⟩
  have sf := s.self_of_nhds.comp x (contDiffAt_const.prodMk contDiffAt_id :
    ContDiffAt ℝ ∞ (fun y : E => (t,y)) x)
  have im := e.map_source u
  rw [ef] at im
  have g := (eg.contDiffAt (e.open_target.mem_nhds im)).snd
  let R := fun y : E => (e.symm (t,y)).2
  have dr : ContDiffAt ℝ ∞ R (F (t,x)) :=
    g.comp_of_eq _ (contDiffAt_const.prodMk contDiffAt_id) (mapsTo_univ _ _) rfl
  have eq : R ∘ (fun y => F (t,y)) =ᶠ[𝓝 x] id := by
    have c : ContinuousAt (fun y : E => (t,y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [c.eventually (e.open_source.mem_nhds u)] with y hy
    have q := e.left_inv hy
    rw [ef] at q
    exact congrArg Prod.snd q
  have d := ((dr.differentiableAt (by simp)).hasFDerivAt.comp x
    (sf.differentiableAt (by simp)).hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) _).congr_of_eventuallyEq eq)
  exact Function.LeftInverse.injective (g := fderiv ℝ R (F (t,x))) (fun y => DFunLike.congr_fun d y)

theorem port : Port_Stmt := by
  intro H h z hz w a
  let F := tube H w
  obtain ⟨V,v,b⟩ := window h z hz a
  have cc : IsCompact circle1 := by simpa [circle1,Metric.sphere] using isCompact_sphere (0:ℂ) 1
  have l : ∀ᶠ x in 𝓝 (standard z), ∀ p ∈ J ×ˢ circle1,
      p ∈ J ×ˢ circle1 → x ∈ V → F (p.1,x) = H p → x = standard p.2 := by
    apply (compactJ.prod cc).eventually_forall_of_forall_eventually
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    by_cases eq : z = y
    · subst y
      have c : ContinuousAt (fun p : E × ℝ × ℂ => standard p.2.2) (standard z,t,z) :=
        continuousAt_snd.snd.prodMk continuousAt_const
      filter_upwards [c.eventually v] with p hv j u e
      exact (b p.2.1 j.1).1 u hv (e.trans (central H w p.2.1 j.2).symm)
    have c : ContinuousAt (fun p : E × ℝ × ℂ => F (p.2.1,p.1)) (standard z,t,y) :=
      (tube_near h w ht hz).self_of_nhds.1.continuousAt.comp_of_eq
        (continuousAt_snd.fst.prodMk continuousAt_fst) rfl
    have d : ContinuousAt (fun p : E × ℝ × ℂ => H p.2) (standard z,t,y) :=
      (hs (p := (t,y)) h ⟨ht,hy⟩).self_of_nhds.continuousAt.comp_of_eq continuousAt_snd rfl
    have ne : F (t,standard z) ≠ H (t,y) :=
      fun e => eq ((h.2 t ht).injective hz hy ((central H w t hz).symm.trans e))
    filter_upwards [(c.sub d).eventually_ne (sub_ne_zero.mpr ne)] with p hp _ _ e
    exact (hp (sub_eq_zero.mpr e)).elim
  obtain ⟨U,m,op,j⟩ := mem_nhds_iff.mp (l.and v)
  have s : U ⊆ V := fun _ hx => (m hx).2
  exact ⟨U,op,j,fun t ht => ⟨(b t ht).1.mono s,fun _ hx => (b t ht).2 _ (s hx)⟩,
    fun t ht x hx y hy => (m hx).1 (t,y) ⟨ht,hy⟩ ⟨ht,hy⟩ (s hx)⟩

end Frontier.RudolphClassical7Port
end

