module

public import Frontier.RudolphClassical6Shell.Statements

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

namespace Frontier.RudolphClassical6Shell
open Frontier.RudolphAmbientPatch

private lemma rad (z : ℂ) : radiusSq (standard z) = ‖z‖^2 := by
  simp [standard,radiusSq,normSq_eq_norm_sq]

private lemma compact : IsCompact disk2 := by
  simpa [disk2, Metric.closedBall] using isCompact_closedBall (0 : ℂ) 1

private lemma away {k b} (h : Disk k b) (base : b 0 = 0)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ z ∈ disk2, t ≤ ‖z‖ → r^2 < radiusSq (b z) := by
  let S := disk2 ∩ {z : ℂ | t ≤ ‖z‖}
  have hs : IsCompact S := compact.inter_right (isClosed_le continuous_const continuous_norm)
  have n : S.Nonempty := ⟨1,by simp [disk2],by simpa using ht.2.le⟩
  obtain ⟨_,_,sub,s⟩ := h.smooth
  obtain ⟨x,hx,l⟩ := hs.exists_isMinOn n
    (rsmooth.continuous.comp_continuousOn (s.continuousOn.mono
      (show S ⊆ _ from fun _ m => sub m.1)))
  have nz : b x ≠ 0 := by
    intro eq
    have z := h.injective hx.1 (show (0:ℂ) ∈ disk2 by simp [disk2]) (eq.trans base.symm)
    have a : t ≤ ‖x‖ := hx.2
    simp [z,ht.1.not_ge] at a
  have pos : (0:ℝ)^2 < radiusSq (b x) := by
    have a := normSq_nonneg (b x).1
    have c := normSq_nonneg (b x).2
    unfold radiusSq
    by_contra! e
    exact nz (Prod.ext (normSq_eq_zero.mp (by linarith)) (normSq_eq_zero.mp (by linarith)))
  filter_upwards [(continuous_id.pow 2).continuousAt.eventually (gt_mem_nhds pos)] with r hr
  intro z hz htz
  exact lt_of_lt_of_le hr (l (show z ∈ S from ⟨hz,htz⟩))

theorem puncture : Puncture_Stmt := by
  intro k d hk hd
  obtain ⟨b,hb,eq,eg⟩ := RudolphClassical6Orientation.match_boundary k d hk hd
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp eg
  obtain ⟨t,tp,lt⟩ := exists_between (lt_min hε zero_lt_one)
  have small (z) (hz : ‖z‖ < t) : b z = standard z :=
    he (by rw [dist_zero_right]; exact hz.trans (lt_min_iff.mp lt).1)
  have t1 := (lt_min_iff.mp lt).2
  refine ⟨b,hb,eq,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (away hb.1 eg.self_of_nhds ⟨tp,t1⟩),mem_nhdsWithin_of_mem_nhds (gt_mem_nhds tp)]
    with r rp ar rt
  change 0 < r at rp
  change r < t at rt
  have sub : annulus r ⊆ disk2 := fun _ hz => hz.2
  obtain ⟨U,o,p,s⟩ := hb.1.smooth
  refine ⟨⟨rp,rt.trans t1⟩,⟨_,o,sub.trans p,s⟩,hb.1.injective.mono sub,
    fun z hz => hb.1.immersion z (sub hz),?_,?_,eq,hb.2,
    t,⟨rt,t1⟩,fun z _ hz => small z hz⟩
  · intro z hz hr
    rcases lt_or_ge ‖z‖ t with ht|ht
    · rw [small z ht,rad]
      nlinarith
    · exact ar z (sub hz) ht
  · intro z hz hp
    exact lt_of_le_of_ne (hb.1.inside (sub hz))
      (fun h => hp.ne ((hb.1.proper _ (sub hz)).mp h))

private lemma right {r : ℝ} {a : Loop} {z : ℂ} (hz : r < ‖z‖) :
    cap r a =ᶠ[𝓝 z] a := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  exact ite_eq_left hy

private lemma left {r : ℝ} {k a : Loop} (h : Shell k a r) {z : ℂ} (hz : ‖z‖ ≤ r) :
    cap r a =ᶠ[𝓝 z] standard := by
  obtain ⟨t,ht,s⟩ := h.collar
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (hz.trans_lt ht.1))]
    with y hy
  change ‖y‖ < t at hy
  by_cases hp : r < ‖y‖
  · exact (ite_eq_left hp).trans (s y ⟨hp.le,(hy.trans ht.2).le⟩ hy)
  · exact ite_eq_right hp

theorem fill : Cap_Stmt := by
  intro k a r hk h
  have on (z) (hz : z ∈ circle1) : cap r a =ᶠ[𝓝 z] a := right (h.range.2.trans_eq (Eq.symm hz))
  have rim : EqOn (cap r a) k circle1 := fun _ hz => (on _ hz).self_of_nhds.trans (h.outer hz)
  have cmp (z) (hz : z ∈ annulus r) : cap r a z = a z := by
    rcases lt_or_eq_of_le hz.1 with hp|hp
    · exact (right hp).self_of_nhds
    · obtain ⟨t,ht,s⟩ := h.collar
      exact ((left h (le_of_eq hp.symm)).self_of_nhds).trans
        (s z hz (hp.symm.trans_lt ht.1)).symm
  obtain ⟨U,o,sub,s⟩ := h.smooth
  have std : ContDiff ℝ ∞ standard := contDiff_id.prodMk contDiff_const
  have low (z) (hz : ‖z‖ ≤ r) : radiusSq (cap r a z) ≤ r^2 := by
    rw [(left h hz).self_of_nhds,rad]
    nlinarith [norm_nonneg z]
  have top (z) (hz : z ∈ disk2) (j : ‖z‖ < 1) : radiusSq (cap r a z) < 1 := by
    rcases le_or_gt ‖z‖ r with l|l
    · exact (low z l).trans_lt (by nlinarith [h.range.1,h.range.2])
    · rw [(right l).self_of_nhds]
      exact h.upper z ⟨l.le,hz⟩ j
  have bottom (z) (hz : z ∈ disk2) (j : r < ‖z‖) : r^2 < radiusSq (cap r a z) := by
    rw [(right j).self_of_nhds]
    exact h.lower z ⟨j.le,hz⟩ j
  have unit (z) (hz : z ∈ circle1) : radiusSq (cap r a z) = 1 := by
    rw [rim hz]
    exact hk.round hz
  refine ⟨⟨⟨?_,?_,?_,?_,?_,rim.image_eq⟩,?_⟩,fun _ hz => cmp _ hz⟩
  · let V := {z | ContDiffAt ℝ ∞ (cap r a) z}
    refine ⟨interior V,isOpen_interior,?_,fun _ hp =>
      (show ContDiffAt ℝ ∞ (cap r a) _ from interior_subset hp).contDiffWithinAt⟩
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    rcases le_or_gt ‖z‖ r with l|l
    · filter_upwards [eventually_eventually_nhds.mpr (left h l)] with p hp
      exact std.contDiffAt.congr_of_eventuallyEq hp
    · filter_upwards [eventually_eventually_nhds.mpr (right (a := a) l),
        o.mem_nhds (sub (show z ∈ annulus r from ⟨l.le,hz⟩))] with p hp hq
      exact (s.contDiffAt (o.mem_nhds hq)).congr_of_eventuallyEq hp
  · intro x hx y hy eq
    rcases le_or_gt ‖x‖ r with p|p <;> rcases le_or_gt ‖y‖ r with q|q
    · rw [(left h p).self_of_nhds,(left h q).self_of_nhds] at eq
      exact congrArg Prod.fst eq
    · exact ((bottom y hy q).not_ge ((congrArg radiusSq eq.symm).trans_le (low x p))).elim
    · exact ((bottom x hx p).not_ge ((congrArg radiusSq eq).trans_le (low y q))).elim
    · rw [(right p).self_of_nhds,(right q).self_of_nhds] at eq
      exact h.inj ⟨p.le,hx⟩ ⟨q.le,hy⟩ eq
  · intro z hz
    rcases le_or_gt ‖z‖ r with p|p
    · rw [(left h p).fderiv_eq]
      have hd := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0:ℂ) z)
      rw [show fderiv ℝ standard z = _ from hd.fderiv]
      exact fun _ _ e => congrArg Prod.fst e
    · rw [(right (a := a) p).fderiv_eq]
      exact h.immersion z ⟨p.le,hz⟩
  · intro z hz
    rcases lt_or_eq_of_le (show ‖z‖ ≤ 1 from hz) with p|p
    · exact (top z hz p).le
    · exact (unit z p).le
  · intro z hz
    refine ⟨fun q => ?_,unit z⟩
    exact (show ‖z‖ ≤ 1 from hz).eq_of_not_lt (fun j => (top z hz j).ne q)
  · intro z hz
    unfold outward
    rw [((on z hz).fun_comp radiusSq).fderiv_eq]
    exact h.neat z hz

theorem criterion : Disk_Stmt := by
  intro k hk
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨b,_,_,e⟩ := puncture k d hk hd
    exact ⟨b,e.exists⟩
  · rintro ⟨a,r,h⟩
    exact ⟨_,(fill _ _ _ hk h).1.1⟩

theorem transport : Transport_Stmt := by
  intro k l hk hl h
  rw [← criterion _ hk,← criterion _ hl]
  have iso := (RudolphAmbientOriented.sphere_iff k l hk hl).mpr h
  have move {x y} (hx : Knot x) (k : Isotopic x y) (s : ∃ d, Disk x d) : ∃ d, Disk y d := by
    obtain ⟨_,_,_,_,h'⟩ := RudolphAmbientTransport.disks x y hx k
    obtain ⟨d,hd⟩ := s
    exact ⟨_,(h'.2.2.2 d hd).2.2.1⟩
  exact ⟨move hk iso,move hl (.symm _ _ iso)⟩

end Frontier.RudolphClassical6Shell
end
