module

public import Frontier.RudolphSmoothBoundary.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Complex
open scoped ContDiff ComplexConjugate
noncomputable section

namespace Frontier.RudolphSmoothBoundary
open Frontier.RudolphSmooth

private def cone (k : Loop) (z : ℂ) : E := z.re^2 • k (exp (z.im * I))

private lemma diff_cone {k : Loop} (hk : Knot k) : Differentiable ℝ (cone k) := by
  have he : Differentiable ℝ (fun z : ℂ => exp (z.im * I)) :=
    ((ofRealCLM.differentiable.comp imCLM.differentiable).mul_const I).cexp
  refine (reCLM.differentiable.pow 2).smul ?_
  intro z
  obtain ⟨u,ho,hs,hc⟩ := hk.smooth
  have hu := hs (show exp (z.im * I) ∈ circle1 from norm_exp_ofReal_mul_I z.im)
  exact ((hc.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).comp z (he z)

/-- Use the unrestricted plane of parameters here. Its real component
squared parametrizes all nonnegative radii. -/
private lemma connected_off (d : Loop) (h : Differentiable ℝ d) :
    IsPathConnected (range d)ᶜ := by
  have low : dimH (range d) < Module.finrank ℝ E := by
    refine h.dimH_range_le.trans_lt ?_
    rw [Module.finrank_prod, finrank_real_complex]
    exact_mod_cast (by decide : 2 < 2+2)
  let lines (x : E) (p : ℂ × ℝ) := x + p.2 • (d p.1 - x)
  have low' (x : E) : dimH (range (lines x)) < Module.finrank ℝ E := by
    have hl : Differentiable ℝ (lines x) := by
      intro p
      exact (differentiableAt_const x).add
        (differentiableAt_snd.smul (((h p.1).comp p differentiableAt_fst).sub
          (differentiableAt_const x)))
    refine hl.dimH_range_le.trans_lt ?_
    rw [Module.finrank_prod, Module.finrank_prod, finrank_real_complex, Module.finrank_self]
    exact_mod_cast (show 2 + 1 < 2 + 2 from by decide)
  have line (x z : E) (hx : x ∈ (range d)ᶜ) (hz : z ∉ range (lines x)) :
      JoinedIn (range d)ᶜ x z := by
    apply JoinedIn.of_segment_subset
    rintro p ⟨a,b,_,_,hab,e⟩ ⟨w,hw⟩
    by_cases hb : b = 0
    · simp [hb] at hab
      simp [hb,hab] at e
      exact hx ⟨w, hw.trans e.symm⟩
    apply hz
    refine ⟨(w,b⁻¹), ?_⟩
    change x + b⁻¹ • (d w - x) = z
    have eq : d w - x = b • (z - x) := by
      rw [hw, ← e, show a = 1 - b by linarith]
      module
    rw [eq, inv_smul_smul₀ hb]
    abel
  obtain ⟨x,hx⟩ := (dense_compl_of_dimH_lt_finrank low).nonempty
  refine ⟨x, hx, ?_⟩
  intro y hy
  have dense : Dense (range (lines x) ∪ range (lines y))ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    rw [dimH_union]
    exact max_lt (low' _) (low' _)
  obtain ⟨z, hz⟩ := dense.nonempty
  exact (line x z hx (fun h => hz (.inl h))).trans (line y z hy (fun h => hz (.inr h))).symm

private lemma in_cone (k : Loop) (r : ℝ) (hr : 0 ≤ r) (z : ℂ) (hz : z ∈ circle1) :
    r • k z ∈ range (cone k) := by
  have e := norm_mul_exp_arg_mul_I z
  rw [show ‖z‖ = 1 from hz, ofReal_one, one_mul] at e
  exact ⟨⟨Real.sqrt r, arg z⟩, by simp [cone, Real.sq_sqrt hr, e]⟩

private lemma positive_rad {k : Loop} {x : E} (hx : x ∉ range (cone k)) :
    0 < radiusSq x := by
  have hx0 : x ≠ 0 := by
    intro e
    apply hx
    exact ⟨0, by simp [cone, e]⟩
  unfold radiusSq
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx0 (Prod.ext h1 h2)
    exact add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr h2)
  exact add_pos_of_pos_of_nonneg (normSq_pos.mpr h1) (normSq_nonneg _)

private lemma rad (a : ℝ) (x : E) : radiusSq (a • x) = a^2 * radiusSq x := by
  simp [radiusSq, normSq_eq_norm_sq, mul_pow, sq_abs, mul_add]

private def unit (x : E) := (Real.sqrt (radiusSq x))⁻¹ • x

private lemma project {k : Loop} (h : Knot k) :
    unit '' (range (cone k))ᶜ = sphere3 \ k '' circle1 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hp := positive_rad hy
    refine ⟨?_, ?_⟩
    · change radiusSq ((Real.sqrt (radiusSq y))⁻¹ • y) = 1
      rw [rad, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · rintro ⟨w, hw, he⟩
      apply hy
      have hh := in_cone k (Real.sqrt (radiusSq y)) (Real.sqrt_nonneg _) w hw
      rw [he, unit, smul_inv_smul₀ (Real.sqrt_pos.mpr hp).ne'] at hh
      exact hh
  · rintro ⟨hs, hn⟩
    change radiusSq x = 1 at hs
    refine ⟨x, ?_, by simp [unit, hs]⟩
    rintro ⟨z, e⟩
    have hz : exp (z.im * I) ∈ circle1 := norm_exp_ofReal_mul_I _
    have hk : radiusSq (k (exp (z.im * I))) = 1 := h.round hz
    rw [← e, cone, rad, hk, mul_one] at hs
    have e' : z.re^2 = 1 := by nlinarith [sq_nonneg z.re]
    exact hn ⟨_, hz, by simpa [cone, e'] using e⟩

theorem knot_complement : KnotComplement_Stmt := by
  intro k hk
  have hc : Continuous radiusSq := (continuous_normSq.comp continuous_fst).add
    (continuous_normSq.comp continuous_snd)
  rw [← project hk]
  apply (connected_off _ (diff_cone hk)).image'
  exact (hc.sqrt.continuousOn.inv₀ (fun _ hx =>
    (Real.sqrt_pos.mpr (positive_rad hx)).ne')).smul continuousOn_id

theorem connected_rim : Rim_Stmt := by
  intro xs k d h hd
  have hk : Knot k := by
    cases h with
    | nil _ hk _ => exact hk
    | one _ _ _ hk _ => exact hk
    | join _ _ _ hk _ => exact hk
  apply Topology.IsInducing.subtypeVal.isPathConnected_iff.mpr
  change IsPathConnected (Subtype.val '' (Subtype.val ⁻¹' sphere3 : Set ↥(complement d)))
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, (exterior k d hd).2.1]
  exact knot_complement k hk

theorem sheets : Sheets_Stmt := by
  intro X Y _ _ f hf U hU x hx y hy
  obtain ⟨p,hp⟩ := hU.joinedIn (f y) hy x hx
  obtain ⟨q,hq,h0⟩ := hf.exists_path_lifts p.toContinuousMap y p.source
  refine ⟨q 1, (congrFun hq 1).trans p.target, ⟨q,h0,rfl⟩, ?_⟩
  intro t
  change f (q t) ∈ U
  rw [show f (q t) = p t from congrFun hq t]
  exact hp t

theorem cyclic_rim : CyclicRim_Stmt := by
  intro xs k d h hd Y _ f hf x hx p hp s hs hq
  have h0 : s 0 ∈ f ⁻¹' rim d := by
    change f (s 0) ∈ rim d
    rw [(hs (s 0)).mpr ⟨0, rfl⟩]
    exact hx
  have succ (j : ℤ) : JoinedIn (f ⁻¹' rim d) (s j) (s (j+1)) := by
    obtain ⟨q, he⟩ := hq j
    refine ⟨q, ?_⟩
    intro t
    change f (q t) ∈ rim d
    rw [he]
    exact hp t
  have move (j : ℤ) : JoinedIn (f ⁻¹' rim d) (s 0) (s j) := by
    induction j using Int.induction_on with
    | zero => exact JoinedIn.refl h0
    | succ n ih => exact ih.trans (succ _)
    | pred n ih =>
      have z := succ (-(n:ℤ) - 1)
      rw [sub_add_cancel] at z
      exact ih.trans z.symm
  refine ⟨s 0, h0, ?_⟩
  intro y hy
  obtain ⟨z,hz,hj⟩ := sheets f hf _ (connected_rim xs k d h hd) x hx y hy
  obtain ⟨j,rfl⟩ := (hs z).mp hz
  exact (move j).trans hj.symm

end Frontier.RudolphSmoothBoundary
end
