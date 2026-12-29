module

public import Frontier.RudolphClassical7Motion.Statements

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
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell
namespace Frontier.RudolphClassical7Motion

-- Relative motion and disk transport adapted from Classical6Ball.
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


private theorem stays (t : ℝ) (F G : Timed)
    (fix : ∀ x ∈ ball4, F (t,x) = x)
    {U : Set ℝ} (hu : t ∈ U) (cv : Convex ℝ U)
    (fram : ∀ u ∈ U, ∀ x ∈ ball4, ∀ᶠ p in 𝓝 (u,x), ContDiffAt ℝ ∞ F p ∧ G (p.1,F p) = p.2)
    (still : ∀ u ∈ U, ∀ x ∈ sphere3, F (u,x) = x)
    (back : ∀ u ∈ U, ∀ x ∈ sphere3, G (u,x) = x) :
    ∀ u ∈ U, Face (fun x => F (u,x)) (fun x => G (u,x)) := by
  intro u h
  refine ⟨?_,?_,fun _ m => still u h _ m⟩
  · intro x hx
    rcases lt_or_eq_of_le (show radiusSq x ≤ 1 from hx) with l|l
    · let f := fun s => radiusSq (F (s,x))
      have c : ContinuousOn f U := fun s hs =>
        (rsmooth.continuous.continuousAt.comp
          ((fram s hs x hx).self_of_nhds.1.continuousAt.comp_of_eq
            (show ContinuousAt (fun v : ℝ => (v,x)) s from continuousAt_id.prodMk continuousAt_const) rfl)).continuousWithinAt
      change f u ≤ 1
      by_contra! q
      have a : f t < 1 := by dsimp [f]; rw [fix x hx]; exact l
      obtain ⟨s,hs,e⟩ := cv.isPreconnected.intermediate_value hu h c ⟨a.le,q.le⟩
      have r := (fram s hs x hx).self_of_nhds.2
      have eq := back s hs (F (s,x)) e
      exact l.ne ((congrArg radiusSq (r.symm.trans eq)).trans e)
    change F (u,x) ∈ ball4
    rw [still u h x l]
    exact hx
  intro x hx
  have c : ContinuousAt (fun y => (u,y)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.eventually (fram u h x hx)] with y hy
  exact ⟨hy.1.comp y (contDiffAt_const.prodMk contDiffAt_id),hy.2⟩

theorem shift : Shift_Stmt := by
  intro t F sm ht still
  let K := ({t} : Set ℝ) ×ˢ ball4
  let f := fun p => (p.1,F p)
  have fix (x : E) : f (t,x) = (t,x) := Prod.ext rfl (ht x)
  have hi : InjOn f K := by
    rintro ⟨s,x⟩ ⟨hs,_⟩ ⟨u,y⟩ ⟨hu,_⟩
    change s = t at hs
    change u = t at hu
    subst s u
    rw [fix,fix]
    exact id
  obtain ⟨e,sub,ef,_,eg⟩ := chart rfl (isCompact_singleton.prod compact) hi (by
    rintro ⟨s,x⟩ ⟨hs,_⟩
    change s = t at hs
    subst s
    exact ⟨Eventually.of_forall fun _ => contDiffAt_fst.prodMk sm.contDiffAt,
      triangular t F ht x sm.contDiffAt⟩)
  let G := fun p => (e.symm p).2
  have fr (x) (hx : x ∈ ball4) :
      ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞ F p ∧ G (p.1,F p) = p.2 := by
    filter_upwards [e.open_source.mem_nhds (sub ⟨rfl,hx⟩)] with p m
    have h0 := e.left_inv m
    rw [ef] at h0
    exact ⟨sm.contDiffAt,congrArg Prod.snd h0⟩
  have br (x) (hx : x ∈ ball4) :
      ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞ G p ∧ F (p.1,G p) = p.2 := by
    have s := sub (show (t,x) ∈ K from ⟨rfl,hx⟩)
    have eq : e (t,x) = (t,x) := by rw [ef,fix]
    have m := e.map_source s
    rw [eq] at m
    filter_upwards [e.open_target.mem_nhds m] with p hp
    have q := e.right_inv hp
    rw [ef] at q
    have q₁ := congrArg Prod.fst q
    change (e.symm p).1 = p.1 at q₁
    have q₂ : F (e.symm p) = p.2 := congrArg Prod.snd q
    exact ⟨(eg.contDiffAt (e.open_target.mem_nhds hp)).snd,
      (congrArg F (show (p.1,G p) = e.symm p from Prod.ext q₁.symm rfl)).trans q₂⟩
  have hG (x) (hx : x ∈ ball4) : G (t,x) = x := by
    have a := (fr x hx).self_of_nhds.2
    rwa [ht] at a

  have common : ∀ᶠ u in 𝓝 t, ∀ x ∈ ball4,
      (∀ᶠ p in 𝓝 (u,x), ContDiffAt ℝ ∞ F p ∧ G (p.1,F p) = p.2) ∧
      (∀ᶠ p in 𝓝 (u,x), ContDiffAt ℝ ∞ G p ∧ F (p.1,G p) = p.2) :=
    compact.eventually_forall_of_forall_eventually fun x hx =>
      (eventually_eventually_nhds.mpr (fr x hx)).and (eventually_eventually_nhds.mpr (br x hx))
  obtain ⟨r,rp,subr⟩ := Metric.mem_nhds_iff.mp common
  let V := Metric.ball t r
  have vt : t ∈ V := Metric.mem_ball_self rp
  have stillG (u) (hu : u ∈ V) (x) (hx : x ∈ sphere3) : G (u,x) = x := by
    have e := (subr hu x (le_of_eq hx)).1.self_of_nhds.2
    rwa [still u x hx] at e
  filter_upwards [Metric.ball_mem_nhds t rp] with u h
  exact ⟨_,stays t F G (fun x _ => ht x) vt (convex_ball t r)
    (fun _ j _ k => (subr j _ k).1) (fun s _ => still s) stillG u h,
    stays t G F hG vt (convex_ball t r) (fun _ j _ k => (subr j _ k).2)
      stillG (fun s _ => still s) u h⟩

theorem disk : Disk_Stmt := by
  intro f g h k d dsk
  have dr (z) (hz : z ∈ circle1) : d z ∈ sphere3 :=
    (dsk.proper _ (le_of_eq hz)).mpr hz
  obtain ⟨U,op,sub,s⟩ := dsk.smooth
  have sd (z) (hz : z ∈ disk2) := s.contDiffAt (op.mem_nhds (sub hz))
  have rim (z) (hz : z ∈ circle1) : (f ∘ d) z = d z := h.1.2.2 (dr z hz)
  have inv (x) (hx : x ∈ ball4) : g (f x) = x := (h.1.2.1 _ hx).self_of_nhds.2
  refine ⟨?_,?_,?_,h.1.1.comp dsk.inside,?_,?_⟩
  · let V := {x | ContDiffAt ℝ ∞ (f ∘ d) x}
    refine ⟨interior V,isOpen_interior,?_,fun _ a => (show ContDiffAt ℝ ∞ (f ∘ d) _ from
      interior_subset a).contDiffWithinAt⟩
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [op.mem_nhds (sub hz),
      (sd z hz).continuousAt.eventually (h.1.2.1 _ (dsk.inside hz))] with y hy hf
    exact hf.1.comp y (s.contDiffAt (op.mem_nhds hy))
  · intro x hx y hy eq
    apply dsk.injective hx hy
    exact (inv _ (dsk.inside hx)).symm.trans ((congrArg g eq).trans (inv _ (dsk.inside hy)))
  · intro z hz x y eq
    have hf := h.1.2.1 _ (dsk.inside hz)
    have hg := (h.2.2.1 _ (h.1.1 (dsk.inside hz))).self_of_nhds.1
    have key : g ∘ f ∘ d =ᶠ[𝓝 z] d :=
      (sd z hz).continuousAt.eventually (hf.mono fun _ a => a.2)
    have de := fderiv_comp z (hg.differentiableAt (by simp))
      ((hf.self_of_nhds.1.comp z (sd z hz)).differentiableAt (by simp))
    rw [key.fderiv_eq] at de
    apply dsk.immersion z hz
    rw [de,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,eq]
  · intro z hz
    constructor
    · intro hy
      have hj : g (f (d z)) = f (d z) := h.2.2.2 hy
      rw [inv _ (dsk.inside hz)] at hj
      exact (dsk.proper _ hz).mp (hj.symm ▸ (show f (d z) ∈ sphere3 from hy))
    · intro hy
      rw [rim z hy]
      exact dr z hy
  · exact (Set.EqOn.image_eq (show EqOn (f ∘ d) d circle1 from fun _ hz =>
      rim _ hz)).trans dsk.rim


end Frontier.RudolphClassical7Motion
end

