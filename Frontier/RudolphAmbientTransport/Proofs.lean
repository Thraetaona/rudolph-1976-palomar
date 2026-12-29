module

public import Frontier.RudolphAmbientTransport.Statements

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

namespace Frontier.RudolphAmbientTransport

open Frontier.RudolphAmbient Frontier.RudolphAmbientMove Frontier.RudolphZZNeat

variable {F G : Timed} {t : ℝ} {k l d : Loop}

theorem germ : Germ_Stmt := by
  intro F G m t
  let f := atTime F t
  let good := {x | radiusSq (f x) = radiusSq x ∧ ContDiffAt ℝ ∞ f x ∧
      Function.Injective (fderiv ℝ f x)}
  have inside : ball4 ⊆ interior good := by
    intro x hx
    have c : ContinuousAt (fun y : E => (t,y)) x := continuousAt_const.prodMk continuousAt_id
    have fd := (smooth (m t).1 hx).continuousAt_fderiv (by simp)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [c.eventually ((m t).1 x hx),
      fd.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds (immersion m t hx))]
      with y hy hi
    exact ⟨hy.2.1,hy.1.comp y (contDiffAt_const.prodMk contDiffAt_id),hi⟩
  obtain ⟨e,sub,ef,_,eg⟩ := RudolphAmbientPatch.chart rfl RudolphAmbientMove.compact
    (inj (m t).1) (by
      intro x hx
      have ev : ∀ᶠ y in 𝓝 x, y ∈ interior good := isOpen_interior.mem_nhds (inside hx)
      exact ⟨ev.mono
        (fun _ h => (show _ ∈ good from interior_subset h).2.1),immersion m t hx⟩)
  let a := e.restrOpen (interior good) isOpen_interior
  have asub : ball4 ⊆ a.source := subset_inter sub inside
  have ae : (⇑a) = f := ef
  have right (x) (hx : x ∈ ball4) : a (atTime G t x) = x := by
    rw [ae]
    exact undo (m t).2 hx
  have ai (x) (hx : x ∈ ball4) : a.symm x = atTime G t x := by
    exact (congrArg a.symm (right x hx).symm).trans
      (a.left_inv (asub (ball (m t).2 hx)))
  refine ⟨a,asub,?_,ae,fun _ h => ai _ h,?_,?_⟩
  · intro x hx
    have q := a.map_source (asub (ball (m t).2 hx))
    rwa [show a (G (t,x)) = x from right x hx] at q
  · intro x hx
    rw [ae]
    exact interior_subset (s := good) hx.2
  · exact eg.mono (fun _ h => h.1)

theorem identify (m : Frame F G) {s u : Set E} (bs : s ⊆ ball4) (bu : u ⊆ ball4)
    (a : MapsTo (atTime F t) s u) (b : MapsTo (atTime G t) u s) :
    Identifies (atTime F t) (atTime G t) s u := by
  have ac : ContinuousOn (atTime F t) s :=
    fun _ h => (smooth (m t).1 (bs h)).continuousAt.continuousWithinAt
  have bc : ContinuousOn (atTime G t) u :=
    fun _ h => (smooth (m t).2 (bu h)).continuousAt.continuousWithinAt
  let e : ↥s ≃ₜ ↥u := {
    toFun := a.restrict _ _ _
    invFun := b.restrict _ _ _
    left_inv := fun x => Subtype.ext (undo (m t).1 (bs x.property))
    right_inv := fun y => Subtype.ext (undo (m t).2 (bu y.property))
    continuous_toFun := ac.domRestrict.subtype_mk _
    continuous_invFun := bc.domRestrict.subtype_mk _ }
  exact ⟨e,fun _ => rfl,fun _ => rfl⟩

theorem identify_iff (m : Frame F G) {s u : Set E} (bs : s ⊆ ball4) (bu : u ⊆ ball4)
    (a : ∀ x ∈ ball4, x ∈ s ↔ atTime F t x ∈ u) :
    Identifies (atTime F t) (atTime G t) s u := by
  apply identify m bs bu (fun _ h => (a _ (bs h)).mp h)
  intro y hy
  apply (a _ (ball (m t).2 (bu hy))).mpr
  change F (t,G (t,y)) ∈ u
  rw [undo (m t).2 (bu hy)]
  exact hy

theorem disk (m : Frame F G) (t : ℝ) (h : Disk k d) :
    Disk (atTime F t ∘ k) (atTime F t ∘ d) := by
  refine ⟨smooth_at_time (m t).1 h.smooth h.inside,
    (inj (m t).1).comp h.injective h.inside,?_,fun _ hz => ball (m t).1 (h.inside hz),?_,?_⟩
  · intro z hz
    obtain ⟨_,op,sub,sm⟩ := h.smooth
    have hd := (sm.contDiffAt (op.mem_nhds (sub hz))).differentiableAt (by simp)
    have hf := (smooth (m t).1 (h.inside hz)).differentiableAt (by simp)
    rw [fderiv_comp z hf hd]
    exact (immersion m t (h.inside hz)).comp (h.immersion z hz)
  · intro z hz
    change radiusSq (F (t,d z)) = 1 ↔ _
    rw [((m t).1 _ (h.inside hz)).self_of_nhds.2.1]
    exact h.proper z hz
  · rw [image_comp,image_comp,h.rim]

private lemma away (m : Frame F G) {s : Set E} (bs : s ⊆ ball4) {x : E} (hx : x ∈ ball4) :
    atTime F t x ∈ atTime F t '' s ↔ x ∈ s := by
  constructor
  · rintro ⟨y,hy,eq⟩
    exact (inj (m t).1 (bs hy) hx eq) ▸ hy
  · exact mem_image_of_mem _

private lemma radial (m : Frame F G) (t : ℝ) (h : Disk k d) {z : ℂ} (hz : z ∈ disk2) :
    outward (atTime F t ∘ d) z = outward d z := by
  obtain ⟨_,op,sub,sm⟩ := h.smooth
  have c : ContinuousAt (fun w => (t,d w)) z :=
    continuousAt_const.prodMk (sm.contDiffAt (op.mem_nhds (sub hz))).continuousAt
  have eq : radiusSq ∘ (atTime F t ∘ d) =ᶠ[𝓝 z] radiusSq ∘ d := by
    filter_upwards [c.eventually ((m t).1 _ (h.inside hz))] with w he
    exact he.2.1
  exact DFunLike.congr_fun eq.fderiv_eq z

theorem transport : Transport_Stmt := by
  intro k l F G hk m c
  have sb : sphere3 ⊆ ball4 := fun _ h => le_of_eq h
  have fe := (m.1 1).1
  have ge := (m.1 1).2
  have eq : EqOn (atTime F 1 ∘ k) l circle1 := fun _ h => c _ h
  refine ⟨identify m.1 (Subset.refl _) (Subset.refl _)
      (fun _ h => ball fe h) (fun _ h => ball ge h),
    identify m.1 sb sb (fun _ h => sphere fe h) (fun _ h => sphere ge h),
    identify_iff m.1 (sdiff_subset.trans sb) (sdiff_subset.trans sb) ?_,?_⟩
  · intro x hx
    have sub : k '' circle1 ⊆ ball4 := (hk.round.image_subset).trans sb
    change radiusSq x = 1 ∧ _ ↔ radiusSq (F (1,x)) = 1 ∧ _
    rw [(fe x hx).self_of_nhds.2.1,← eq.image_eq,image_comp,away m.1 sub hx]
  intro d hd
  have ad := disk m.1 1 hd
  have pd : Disk l (atTime F 1 ∘ d) := { ad with rim := ad.rim.trans eq.image_eq }
  refine ⟨smooth_family m.1 hd.smooth hd.inside,fun t => disk m.1 t hd,pd,
    identify_iff m.1 sdiff_subset sdiff_subset ?_,fun _ hz => radial m.1 1 hd hz,?_⟩
  · intro x hx
    unfold complement
    rw [image_comp,Set.mem_sdiff,Set.mem_sdiff,away m.1 hd.inside.image_subset hx]
    exact and_congr (iff_of_true hx (ball fe hx)) Iff.rfl
  · constructor
    · intro h
      exact ⟨pd,fun z hz => by rw [radial m.1 1 hd (le_of_eq hz)]; exact h.2 z hz⟩
    · intro h
      exact ⟨hd,fun z hz => by rw [← radial m.1 1 hd (le_of_eq hz)]; exact h.2 z hz⟩

theorem disks : Disks_Stmt := by
  intro k l hk h
  obtain ⟨F,G,m,c⟩ := ambient _ _ h
  exact ⟨F,G,m,c,transport hk m c⟩

end Frontier.RudolphAmbientTransport
end
