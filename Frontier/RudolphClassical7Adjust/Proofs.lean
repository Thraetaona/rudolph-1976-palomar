module

public import Frontier.RudolphClassical7Adjust.Statements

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
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim
namespace Frontier.RudolphClassical7Adjust

theorem inter {k d g} (a : Collar k d) (b : Collar k g) (t : ℝ) (ht : t ∈ J) :
    Collar k (fun z => d z + t • (g z - d z)) := by
  obtain ⟨U,u,p,e⟩ := a.1
  obtain ⟨V,v,q,f⟩ := b.1
  have j (z) (hz : z ∈ circle1) : d z + t • (g z - d z) = k z := by
    rw [a.2.1 hz,b.2.1 hz,sub_self,smul_zero,add_zero]
  refine ⟨⟨U ∩ V,u.inter v,subset_inter p q,(e.mono inter_subset_left).add
    ((contDiffOn_const (c := t)).smul ((f.mono inter_subset_right).sub (e.mono inter_subset_left)))⟩,
    fun _ hz => j _ hz,?_⟩
  intro z hz
  have d' := ((e.contDiffAt (u.mem_nhds (p hz))).differentiableAt (by simp)).hasFDerivAt
  have g' := ((f.contDiffAt (v.mem_nhds (q hz))).differentiableAt (by simp)).hasFDerivAt
  have m := d'.add ((g'.sub d').const_smul t)
  have dr (x : E) := (rsmooth.differentiable (by simp) x).hasFDerivAt
  have A := a.2.2 z hz
  have B := b.2.2 z hz
  unfold outward at A B ⊢
  rw [(dr _ |>.comp z d').fderiv,ContinuousLinearMap.comp_apply,a.2.1 hz] at A
  rw [(dr _ |>.comp z g').fderiv,ContinuousLinearMap.comp_apply,b.2.1 hz] at B
  change 0 < fderiv ℝ (radiusSq ∘ (d + t • (g - d))) z z
  rw [show fderiv ℝ _ z = _ from ((dr _).comp z m).fderiv,ContinuousLinearMap.comp_apply]
  change 0 < fderiv ℝ radiusSq (d z + t • (g z - d z))
    (fderiv ℝ d z z + t • (fderiv ℝ g z z - fderiv ℝ d z z))
  rw [j z hz,map_add,map_smul,map_sub,smul_eq_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) A.le,mul_nonneg ht.1 B.le,ht.1,ht.2]

theorem change : Change_Stmt := by
  intro k f K S g B
  obtain ⟨d,nd,eq,_⟩ := puncture k f K S
  have A : Collar k d := by
    obtain ⟨_,op,sub,q⟩ := nd.1.smooth
    exact ⟨⟨_,op,fun _ hz => sub (le_of_eq hz),q⟩,eq,nd.2⟩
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
  have l (t) (ht : t ∈ J) : ∀ᶠ u in 𝓝[J] t, Fits k (H t) ↔ Fits k (H u) := by
    have L : Collar k (H t) := inter A B t ht
    obtain ⟨P,s,E0,R⟩ := extend K L Δ sm Z
    let F := fun x : ℝ × E => x.2 + (x.1-t) • P x.2
    have dF : ContDiff ℝ ∞ F := contDiff_snd.add
      ((contDiff_fst.sub contDiff_const).smul (s.comp contDiff_snd))
    have e := shift t F dF (fun _ => by simp [F]) (fun _ _ h => by simp [F,E0 h])
    filter_upwards [mem_nhdsWithin_of_mem_nhds e] with u hu
    obtain ⟨r,h⟩ := hu
    have act (z) (hz : z ∈ circle1) : ∀ᶠ y in 𝓝 z, F (u,H t y) = H u y := by
      filter_upwards [R z hz] with y hy
      unfold F
      rw [hy]
      unfold H
      module
    constructor
    · rintro ⟨d',b,c⟩
      refine ⟨_,Frontier.RudolphClassical7Motion.disk h _ _ b,?_⟩
      intro z hz
      filter_upwards [c z hz,act z hz] with y hy eq'
      rw [Function.comp_apply,hy]
      exact eq'
    rintro ⟨d',b,c⟩
    refine ⟨_,Frontier.RudolphClassical7Motion.disk (show Pair r _ from h.symm) _ _ b,?_⟩
    intro z hz
    have m : H t z ∈ ball4 := by rw [L.2.1 hz]; exact le_of_eq (K.round hz)
    filter_upwards [c z hz,act z hz,
      (smooth L.1 hz).self_of_nhds.continuousAt.eventually (h.1.2.1 _ m)] with y hy eq' j
    rw [Function.comp_apply,hy,← eq']
    exact j.2
  have c : IsPreconnected J := isPreconnected_Icc
  have m := c.induction₂ (fun a b => Fits k (H a) ↔ Fits k (H b)) l
    (fun _ _ _ _ _ _ u v => u.trans v) (fun _ _ _ _ e => e.symm)
    (show (0:ℝ) ∈ J from ⟨le_rfl,zero_le_one⟩) (show (1:ℝ) ∈ J from ⟨zero_le_one,le_rfl⟩)
  have h0 : H 0 = d := by funext z; simp [H]
  have h1 : H 1 = g := by funext z; simp [H,Δ]
  rw [h0,h1] at m
  exact m.mp ⟨_,nd.1,fun _ _ => .rfl⟩

theorem collars : Collars_Stmt := by
  intro k g h s
  rw [← criterion _ h]
  exact ⟨fun ⟨d,D,_⟩ => ⟨d,D⟩,fun ⟨_,D⟩ => change h D g s⟩

end Frontier.RudolphClassical7Adjust
end

