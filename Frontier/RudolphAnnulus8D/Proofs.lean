module

public import Frontier.RudolphAnnulus8D.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
  Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust
  Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
  Frontier.RudolphClassical7Wide Frontier.RudolphClassical7Widen
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C
namespace Frontier.RudolphAnnulus8D

variable {k l a : Loop} {r : ℝ}

theorem masked (q : r ∈ Ioo (0:ℝ) 1) {x : E} (h : x ∈ sphere3) :
    ∀ᶠ y in 𝓝 x, mask r y = 1 := by
  have v : 0 < 1-r^2 := by nlinarith [q.1,q.2]
  have e : (3+r^2)/4 < radiusSq x := by rw [show radiusSq x = 1 from h]; linarith
  filter_upwards [rsmooth.continuous.continuousAt.eventually (lt_mem_nhds e)] with y hy
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ v]
  linarith

theorem active : Outer_Stmt := by
  intro k l r a K W T
  have q := T.1.range
  obtain ⟨d,U,A,X⟩ := neat K W T
  let g := cone k
  have B : Collar k g := outwardCone K
  let Fits := fun b : Loop => ∃ e, Direct k l r e ∧ (Straight a l r → Straight e l r) ∧
    ∀ z ∈ circle1, e =ᶠ[𝓝 z] b
  let Δ := g - d
  let H := fun t : ℝ => fun z => d z + t • Δ z
  have sm : SmoothNear circle1 Δ := by
    obtain ⟨U,u,p,e⟩ := A.1
    obtain ⟨V,v,q,l⟩ := B.1
    exact ⟨U ∩ V,u.inter v,subset_inter p q,
      (l.mono inter_subset_right).sub (e.mono inter_subset_left)⟩
  have Z : EqOn Δ 0 circle1 := by
    intro z hz
    simp [Δ,A.2.1 hz,B.2.1 hz]
  have l' (t) (ht : t ∈ J) : ∀ᶠ u in 𝓝[J] t, Fits (H t) ↔ Fits (H u) := by
    have L : Collar k (H t) := inter A B t ht
    obtain ⟨P,s,E0,R⟩ := extend K L Δ sm Z
    let F := fun x : ℝ × E => x.2 + (x.1-t) • (mask r x.2 • P x.2)
    have sM : ContDiff ℝ ∞ (mask r) :=
      Real.smoothTransition.contDiff.comp
        ((((contDiff_const.mul rsmooth).sub contDiff_const).sub contDiff_const).div_const _)
    have dF : ContDiff ℝ ∞ F := contDiff_snd.add
      ((contDiff_fst.sub contDiff_const).smul ((sM.smul s).comp contDiff_snd))
    have e := shift t F dF (fun _ => by simp [F]) (fun _ _ h => by simp [F,E0 h])
    filter_upwards [mem_nhdsWithin_of_mem_nhds e] with u hu
    obtain ⟨b,h⟩ := hu
    have st : Keep r (fun x => F (u,x)) := by
      intro x hx
      have o : mask r x = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith [q.1,q.2]))
      simp [F,o]
    have act (z) (hz : z ∈ circle1) : ∀ᶠ y in 𝓝 z, F (u,H t y) = H u y := by
      have m : H t z ∈ sphere3 := by rw [L.2.1 hz]; exact K.round hz
      filter_upwards [R z hz,
        (localD L.1 hz).self_of_nhds.continuousAt.eventually (masked q m)] with y hy hm
      unfold F
      rw [hy,hm,one_smul]
      unfold H
      module
    constructor
    · rintro ⟨d',b',c,j⟩
      obtain ⟨V,N⟩ := carry K W b' h st
      refine ⟨_,V,N ∘ c,?_⟩
      intro z hz
      filter_upwards [j z hz,act z hz] with y hy eq'
      rw [Function.comp_apply,hy]
      exact eq'
    rintro ⟨d',b',c,j⟩
    obtain ⟨V,N⟩ := carry K W b' (show Pair b _ from h.symm) (fix h st q)
    refine ⟨_,V,N ∘ c,?_⟩
    intro z hz
    have m : H t z ∈ ball4 := by rw [L.2.1 hz]; exact le_of_eq (K.round hz)
    filter_upwards [j z hz,act z hz,
      (localD L.1 hz).self_of_nhds.continuousAt.eventually (h.1.2.1 _ m)] with y hy eq' p
    rw [Function.comp_apply,hy,← eq']
    exact p.2
  have c : IsPreconnected J := isPreconnected_Icc
  have m := c.induction₂ (fun a b => Fits (H a) ↔ Fits (H b)) l'
    (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ e => e.symm)
    (show (0:ℝ) ∈ J from ⟨le_rfl,zero_le_one⟩) (show (1:ℝ) ∈ J from ⟨zero_le_one,le_rfl⟩)
  have h0 : H 0 = d := by funext z; simp [H]
  have h1 : H 1 = g := by funext z; simp [H,Δ]
  rw [h0,h1] at m
  obtain ⟨b,J',s,j⟩ := m.mp ⟨_,U,X,fun _ _ => .rfl⟩
  exact ⟨b,J',j,s⟩

theorem both : Both_Stmt := by
  intro k l r a K L T
  obtain ⟨b,V,S,_⟩ := active L K (rotate K L T)
  have q := T.1.range.1
  have s := straight L q zero_lt_one S
  rw [div_one] at s
  obtain ⟨c,Q,R,D⟩ := active K L (rotate L K V)
  exact ⟨c,Q,R,D s⟩

end Frontier.RudolphAnnulus8D
end
