module

public import Frontier.RudolphAmbientRim.Statements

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

namespace Frontier.RudolphAmbientRim

open Frontier.RudolphAmbient Frontier.RudolphAmbientMove Frontier.RudolphAmbientTransport
  Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing Frontier.RudolphTube
  Frontier.RudolphCapPage Frontier.RudolphFlight Frontier.RudolphPhase

variable {F G : Timed} {e e' : OpenPartialHomeomorph E E} {a r : ℝ} {d : Loop}

theorem back (h : ↥(outer e a) ≃ₜ ↥(outer e' a))
    (rim : ∀ x (p : Solid), p.1.val ∈ circle1 →
      (x.val = e (coord a true p) ↔ (h x).val = e' (coord a true p))) :
    Back h := by
  intro s φ M m
  let N : Motion ↥(outer e a) := {
    go := ⟨fun p => h.symm (M.go (p.1,h p.2)),h.symm.continuous.comp
      (M.go.continuous.comp (continuous_fst.prodMk (h.continuous.comp continuous_snd)))⟩
    start := fun x => by
      change h.symm (M.go (0,h x)) = x
      rw [M.start,h.symm_apply_apply]
    add := fun t u x => by
      change h.symm (M.go (t,h (h.symm (M.go (u,h x))))) = h.symm (M.go (t+u,h x))
      rw [h.apply_symm_apply,M.add] }
  have go (t) (x) : h (N.go (t,x)) = M.go (t,h x) := h.apply_symm_apply _
  refine ⟨N,⟨?_,?_⟩,go⟩
  · intro t x
    change φ (h (N.go (t,x))) = cis t * φ (h x)
    rw [go,m.1]
  · intro x p hp eq
    obtain ⟨val,flow⟩ := m.2 _ _ hp ((rim _ _ hp).mp eq)
    refine ⟨val,fun t => (rim _ _ (show (roll s t p).1.val ∈ circle1 from hp)).mpr ?_⟩
    rw [go,flow]

private lemma band (h : Tube d e r) (p : E)
    (m : p ∈ disk2 ×ˢ Metric.closedBall (0:ℂ) r) :
    e p ∈ ball4 := (h.ball _ (h.band m)).mpr m.1

private lemma tube (m : Frame F G) (t : ℝ) (h : Tube d e r) :
    ∃ e' : OpenPartialHomeomorph E E, Tube (atTime F t ∘ d) e' r ∧
      (⇑e') = atTime F t ∘ (⇑e) := by
  obtain ⟨b,sub,_,bf,_,prop,_⟩ := germ m t
  have db (z) (hz : z ∈ disk2) : d z ∈ b.source := by
    rw [← h.zero z hz]
    exact sub (band h _ ⟨hz,Metric.mem_closedBall_self h.pos.le⟩)
  let f := e.trans b
  have eq : (⇑f) = atTime F t ∘ (⇑e) := by
    change (⇑b) ∘ (⇑e) = _
    rw [bf]
  refine ⟨f,⟨h.pos,fun p hp => ⟨h.band hp,sub (band h p hp)⟩,?_,?_,?_,?_,?_⟩,eq⟩
  · intro z hz
    rw [eq,Function.comp_apply,h.zero z hz]
    rfl
  · intro p hp
    change radiusSq (b (e p)) ≤ 1 ↔ _
    rw [(prop (e p) hp.2).1]
    exact h.ball p hp.1
  · intro p hp
    change radiusSq (b (e p)) = 1 ↔ _
    rw [(prop (e p) hp.2).1]
    exact h.sphere p hp.1
  · intro p hp
    rw [← h.section_iff p hp.1]
    constructor
    · rintro ⟨z,hz,ez⟩
      refine ⟨z,hz,b.injOn (db z hz) hp.2 ?_⟩
      rw [bf]
      exact ez.trans (congrFun eq p)
    · rintro ⟨z,hz,ez⟩
      exact ⟨z,hz,(congrArg (atTime F t) ez).trans (congrFun eq p).symm⟩
  · intro p hp
    obtain ⟨s,i⟩ := h.smooth p hp.1
    obtain ⟨_,a,j⟩ := prop (e p) hp.2
    change ContDiffAt ℝ 1 ((⇑b) ∘ (⇑e)) p ∧ Function.Injective (fderiv ℝ ((⇑b) ∘ (⇑e)) p)
    refine ⟨(a.of_le (by simp)).comp p s,?_⟩
    rw [fderiv_comp p (a.differentiableAt (by simp)) (s.differentiableAt one_ne_zero)]
    exact j.comp i

private lemma hole (m : Frame F G) (t : ℝ) (h : Tube d e r)
    (h' : Tube (atTime F t ∘ d) e' r) (eq : (⇑e') = atTime F t ∘ (⇑e))
    (lt : a < r) {x : E} (hx : x ∈ ball4) :
    x ∈ hollow e a ↔ atTime F t x ∈ hollow e' a := by
  have small (p : E) (ha : ‖p.2‖ < a) : p.2 ∈ Metric.closedBall (0:ℂ) r := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (ha.trans lt).le
  constructor
  · rintro ⟨p,⟨hp,ha⟩,ep⟩
    have bd := (h.ball p hp).mp (ep.symm ▸ hx)
    exact ⟨p,⟨h'.band ⟨bd,small p ha⟩,ha⟩,(congrFun eq p).trans (congrArg _ ep)⟩
  · rintro ⟨p,⟨hp,ha⟩,ep⟩
    have bd := (h'.ball p hp).mp (show e' p ∈ ball4 from
      ep.symm ▸ (show atTime F t x ∈ ball4 from ball (m t).1 hx))
    have source : p ∈ disk2 ×ˢ Metric.closedBall (0:ℂ) r := ⟨bd,small p ha⟩
    exact ⟨p,⟨h.band source,ha⟩,inj (m t).1 (band h p source) hx
      ((congrFun eq p).symm.trans ep)⟩

theorem carry : Tube_Stmt := by
  intro F G m t d e r h
  obtain ⟨e',h',eq⟩ := tube m t h
  refine ⟨e',h',eq,?_⟩
  intro a pos lt
  have iff' := fun x hx => hole m t h h' eq lt (x := x) hx
  have sb : sphere3 ⊆ ball4 := fun _ hx => le_of_eq hx
  have out : Identifies (atTime F t) (atTime G t) (outer e a) (outer e' a) := by
    refine identify_iff m (sdiff_subset.trans sb) (sdiff_subset.trans sb) ?_
    intro x hx
    change radiusSq x = 1 ∧ _ ↔ radiusSq (F (t,x)) = 1 ∧ _
    rw [((m t).1 x hx).self_of_nhds.2.1,iff' x hx]
  obtain ⟨i,ia,ib⟩ := out
  have rim (x : ↥(outer e a)) (p : Solid) (_hp : p.1.val ∈ circle1) :
      x.val = e (coord a true p) ↔ (i x).val = e' (coord a true p) := by
    have z : coord a true p ∈ disk2 ×ˢ Metric.closedBall (0:ℂ) r := by
      refine ⟨p.1.property,?_⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      change ‖a • p.2.val‖ ≤ r
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,show ‖p.2.val‖ = 1 from p.2.property,mul_one]
      exact lt.le
    rw [ia,eq,Function.comp_apply]
    exact ((inj (m t).1).eq_iff (sb x.property.1) (band h _ z)).symm
  refine ⟨identify_iff m sdiff_subset sdiff_subset ?_,i,ia,ib,rim,back i rim,back i.symm ?_⟩
  · intro x hx
    unfold RudolphDiskExterior.exterior
    rw [Set.mem_sdiff,Set.mem_sdiff,iff' x hx]
    exact and_congr (iff_of_true hx (ball (m t).1 hx)) Iff.rfl
  · intro x p hp
    simpa only [i.apply_symm_apply] using (rim (i.symm x) p hp).symm

theorem change : Change_Stmt := by
  intro k l hk h
  obtain ⟨F,G,m,c,p⟩ := disks _ _ hk h
  exact ⟨F,G,m,c,p,fun _ he => carry m.1 1 he⟩

end Frontier.RudolphAmbientRim
end
