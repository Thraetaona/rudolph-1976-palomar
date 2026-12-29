module

public import Frontier.RudolphDisk6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphDisk6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical

theorem rotation : Rotation_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A D k t
  induction t with
  | zero =>
    refine ⟨1,fun z => ?_⟩
    simp [rotate]
  | succ t ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨D.frames.delta (D.frames.next^[t] k) * q,fun z => ?_⟩
    rw [iterate_succ_apply',hq,D.discs,iterate_succ_apply']
    congr 1
    exact Subtype.ext (by simp [rotate,mul_assoc])

theorem nonemptyRegular {Z : Type} [TopologicalSpace Z] (w : Z ≃ₜ Z) (g : Core → Z)
    (inj : Injective g) (c : Continuous g)
    (fin : {x | ¬ RegularAt w x ∧ Joined (g zero) x}.Finite) :
    ∃ z, RegularAt w (g z) ∧ Joined (g zero) (g z) := by
  have path (z : Core) : Joined (g zero) (g z) := by
    have conv : Convex ℝ {z : ℂ | ‖z‖ < 1} := by
      simpa only [Metric.ball,dist_zero_right] using convex_ball (0:ℂ) 1
    have pc := conv.isPathConnected ⟨zero.val,zero.property⟩
    exact (show Joined zero z from (pc.joinedIn _ zero.property _ z.property).joined_subtype).map c
  let a (i : ℕ) : Core := ⟨((i:ℂ) + 2)⁻¹,by
    rw [norm_inv,show (i:ℂ) + 2 = (((i:ℝ)+2:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])⟩
  have ai : Injective a := by
    intro x y eq
    have e : ((x:ℂ)+2)⁻¹ = ((y:ℂ)+2)⁻¹ := congrArg Subtype.val eq
    exact_mod_cast add_right_cancel (inv_inj.mp e)
  by_contra! neg
  let B := {x | ¬ RegularAt w x ∧ Joined (g zero) x}
  let _ : Finite B := fin.to_subtype
  let F (n : ℕ) : B := ⟨g (a n),fun r => neg _ r (path _),path _⟩
  let _ : Finite ℕ := Finite.of_injective F (fun _ _ h => ai (inj (congrArg Subtype.val h)))
  exact _root_.not_finite ℕ

theorem inverse (t : ℝ) : inverseTurn t = (starRingEnd ℂ) (cis t : ℂ) := by
  change inverseTurn t = (starRingEnd ℂ) (Circle.exp _ : ℂ)
  apply Complex.ext
  · simp only [inverseTurn,Complex.conj_re,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
    congr 1
    ring
  simp only [inverseTurn,Complex.conj_im,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  congr 2
  ring

theorem localData : Local_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A D k N hn c fin
  let g := disk D.γ k
  obtain ⟨z₀,reg,joined⟩ := nonemptyRegular D.w g (chart D.γ k).injective
    (chart D.γ k).continuous fin
  have diskclock (t : ℕ) : (∀ z, D.w^[t] (g z) = g z) ↔ N ∣ t := by
    refine ⟨fun h => (c t).mp (fun y hy => reg t (h z₀) y (joined.symm.trans hy)),?_⟩
    intro h z
    have conv : Convex ℝ {z : ℂ | ‖z‖ < 1} := by
      simpa only [Metric.ball,dist_zero_right] using convex_ball (0:ℂ) 1
    have pc := conv.isPathConnected ⟨zero.val,zero.property⟩
    exact (c t).mpr h _ ((show Joined zero z from
      (pc.joinedIn _ zero.property _ z.property).joined_subtype).map (chart D.γ k).continuous)
  let d := minimalPeriod D.w (g zero)
  have per : IsPeriodicPt D.w N (g zero) := (diskclock N).mpr dvd_rfl _
  have hd : 0 < d := per.minimalPeriod_pos (by omega)
  obtain ⟨e,size⟩ := per.minimalPeriod_dvd
  change N = d * e at size
  have he : 0 < e := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at size; omega)
  obtain ⟨q,hq⟩ := rotation D k d
  have hk := (inject ((hq zero).symm.trans (isPeriodicPt_minimalPeriod D.w (g zero)))).1
  rw [hk] at hq
  obtain ⟨t,ht⟩ := Circle.exp_surjective q
  let θ := t / (2*Real.pi)
  have angle : cis θ = q := by
    change Circle.exp (t / (2*Real.pi) * (2*Real.pi)) = q
    rwa [div_mul_cancel₀ _ (by positivity)]
  have step (u : ℕ) (z : Core) : D.w^[d*u] (g z) = g (rotate (q^u) z) := by
    rw [iterate_mul]
    induction u with
    | zero => simp [rotate]
    | succ u ih =>
      rw [iterate_succ_apply',ih]
      unfold g
      rw [hq,pow_succ']
      congr 1
      exact Subtype.ext (by simp [rotate,mul_assoc])
  have exactOrder (u : ℕ) : inverseTurn θ ^ u = 1 ↔ e ∣ u := by
    rw [inverse,angle,← map_pow,← Circle.coe_pow,
      show (starRingEnd ℂ) (↑(q ^ u) : ℂ) = 1 ↔ q ^ u = 1 by
        rw [← Circle.coe_eq_one,← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff,map_one]]
    rw [← Nat.mul_dvd_mul_iff_left hd,← size,← diskclock]
    constructor
    · intro h z
      rw [step,h]
      simp [rotate]
    intro h
    have hz := h probe
    rw [step] at hz
    exact unique (((chart D.γ k).injective hz).trans (Subtype.ext (by simp [rotate])))
  have prim : IsPrimitiveRoot (inverseTurn θ) e :=
    ⟨(exactOrder e).mpr dvd_rfl,fun u h => (exactOrder u).mp h⟩
  refine ⟨⟨d,e,size.symm,θ,prim⟩,rfl,?_,?_⟩
  · intro z
    change D.w^[d] _ = disk D.γ k (rotate (cis θ) z)
    rw [angle,hq]
  intro z nz
  have hper : IsPeriodicPt D.w N (g z) := (diskclock N).mpr dvd_rfl _
  apply Nat.dvd_antisymm hper.minimalPeriod_dvd
  let u := minimalPeriod D.w (g z)
  obtain ⟨q',h⟩ := rotation D k u
  obtain ⟨same,eq⟩ := inject ((h z).symm.trans (isPeriodicPt_minimalPeriod D.w (g z)))
  have one : q' = 1 := Circle.coe_injective (mul_right_cancel₀
    (show z.val ≠ 0 from fun he => nz (Subtype.ext he))
    ((congrArg Subtype.val eq).trans (by simp)))
  apply (diskclock u).mp
  intro x
  unfold g
  rw [h,same,one]
  simp [rotate]

end Frontier.RudolphDisk6
end
