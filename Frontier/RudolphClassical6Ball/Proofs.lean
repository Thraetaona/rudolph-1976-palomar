module

public import Frontier.RudolphClassical6Ball.Statements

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

namespace Frontier.RudolphClassical6Ball
open Frontier.RudolphAmbientPatch
open Frontier.RudolphAmbientMove (Timed compact)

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

private lemma common (t : ℝ) (F G : Timed)
    (loc : ∀ x ∈ ball4, ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞ F p ∧ G (p.1,F p) = p.2)
    (fix : ∀ x ∈ ball4, F (t,x) = x)
    (still : ∀ x ∈ sphere3, ∀ᶠ p in 𝓝 (t,x), F p = p.2) :
    ∀ᶠ u in 𝓝 t, Side (fun x => F (u,x)) (fun x => G (u,x)) := by
  have near : ∀ᶠ u in 𝓝 t, ∀ x ∈ ball4,
      (∀ᶠ p in 𝓝 (u,x), ContDiffAt ℝ ∞ F p ∧ G (p.1,F p) = p.2) ∧
      (radiusSq (F (u,x)) < 1 ∨ ∀ᶠ p in 𝓝 (u,x), F p = p.2) ∧
      (x ∈ sphere3 → ∀ᶠ p in 𝓝 (u,x), F p = p.2) := by
    apply compact.eventually_forall_of_forall_eventually
    intro x hx
    have base := eventually_eventually_nhds.mpr (loc x hx)
    rcases lt_or_eq_of_le (show radiusSq x ≤ 1 from hx) with lt|eq
    · have j : radiusSq (F (t,x)) < 1 := by rw [fix x hx]; exact lt
      have fc := rsmooth.continuous.continuousAt.comp (loc x hx).self_of_nhds.1.continuousAt
      filter_upwards [base,fc.eventually (gt_mem_nhds j),
        (rsmooth.continuous.comp continuous_snd).continuousAt.eventually (gt_mem_nhds lt)]
        with p hp hj hk
      exact ⟨hp,.inl hj,fun he => (ne_of_lt hk he).elim⟩
    · filter_upwards [base,eventually_eventually_nhds.mpr (still x eq)] with p hp still'
      exact ⟨hp,.inr still',fun _ => still'⟩
  filter_upwards [near] with u hu
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases (hu x hx).2.1 with h|h
    · exact h.le
    · change F (u,x) ∈ ball4
      rw [h.self_of_nhds]
      exact hx
  · intro x hx
    have c : ContinuousAt (fun y => (u,y)) x := continuousAt_const.prodMk continuousAt_id
    filter_upwards [c.eventually (hu x hx).1] with y hy
    exact ⟨hy.1.comp y (contDiffAt_const.prodMk contDiffAt_id),hy.2⟩
  · intro x hx
    have c : ContinuousAt (fun y => (u,y)) x := continuousAt_const.prodMk continuousAt_id
    exact c.eventually ((hu x (le_of_eq hx)).2.2 hx)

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
  have stillG (x) (hx : x ∈ sphere3) : ∀ᶠ p in 𝓝 (t,x), G p = p.2 := by
    filter_upwards [fr x (le_of_eq hx),still x hx] with p h m
    rw [m] at h
    exact h.2
  filter_upwards [common t F G fr (fun x _ => ht x) still,
    common t G F br hG stillG] with u hu hv
  exact ⟨_,hu,hv⟩

theorem disk : Disk_Stmt := by
  intro f g h k d hd
  obtain ⟨dsk,ht⟩ := hd
  have dr (z) (hz : z ∈ circle1) : d z ∈ sphere3 :=
    (dsk.proper _ (le_of_eq hz)).mpr hz
  obtain ⟨U,op,sub,s⟩ := dsk.smooth
  have sd (z) (hz : z ∈ disk2) := s.contDiffAt (op.mem_nhds (sub hz))
  have rim (z) (hz : z ∈ circle1) : (f ∘ d) =ᶠ[𝓝 z] d :=
    (h.1.2.2 _ (dr z hz)).comp_tendsto (sd z (le_of_eq hz)).continuousAt
  have inv (x) (hx : x ∈ ball4) : g (f x) = x := (h.1.2.1 _ hx).self_of_nhds.2
  refine ⟨⟨⟨?_,?_,?_,h.1.1.comp dsk.inside,?_,?_⟩,?_⟩,rim⟩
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
      have hj : g (f (d z)) = f (d z) := (h.2.2.2 _ hy).self_of_nhds
      rw [inv _ (dsk.inside hz)] at hj
      exact (dsk.proper _ hz).mp (hj.symm ▸ (show f (d z) ∈ sphere3 from hy))
    · intro hy
      rw [(rim z hy).self_of_nhds]
      exact dr z hy
  · exact (Set.EqOn.image_eq (show EqOn (f ∘ d) d circle1 from fun _ hz =>
      (rim _ hz).self_of_nhds)).trans dsk.rim
  · intro z hz
    unfold outward
    rw [((rim z hz).fun_comp radiusSq).fderiv_eq]
    exact ht z hz

end Frontier.RudolphClassical6Ball
end
