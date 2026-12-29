module

public import Frontier.RudolphClassical7Wide.Statements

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
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome Frontier.RudolphClassical7Vertical Frontier.RudolphClassical7Fold Frontier.RudolphClassical7Piece
open Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
namespace Frontier.RudolphClassical7Wide


variable {k l d a : Loop} {r : ℝ}

theorem localD {U : Set ℂ} {z} (p : SmoothNear U a) (h : z ∈ U) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ a y := by
  obtain ⟨_,op,sub,s⟩ := p
  filter_upwards [op.mem_nhds (sub h)] with y hy
  exact s.contDiffAt (op.mem_nhds hy)

theorem ofLocal {U : Set ℂ} (p : ∀ z ∈ U, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ a y) :
    SmoothNear U a := by
  let V := {y | ContDiffAt ℝ ∞ a y}
  exact ⟨interior V,isOpen_interior,fun _ h => mem_interior_iff_mem_nhds.mpr (p _ h),
    fun _ h => (show ContDiffAt ℝ ∞ a _ from interior_subset h).contDiffWithinAt⟩

theorem scaleRad (r : ℝ) (x : E) : radiusSq (r • x) = r^2*radiusSq x := by
  simp [radiusSq,normSq_eq_norm_sq,mul_pow,sq_abs,mul_add]

theorem nz {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : r ≠ 0) : Function.Injective (fun x : V => r • x) := by
  intro x y e
  exact (inv_smul_smul₀ p x).symm.trans ((congrArg (fun u : V => r⁻¹ • u) e).trans
    (inv_smul_smul₀ p y))

theorem zoomD {z} {U : Set ℂ} (p : r ≠ 0) (A : SmoothNear U a)
    (J : ∀ u ∈ U, Function.Injective (fderiv ℝ a u)) (h : r⁻¹ • z ∈ U) :
    (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (zoom r a) w) ∧
    Function.Injective (fderiv ℝ (zoom r a) z) := by
  have C : ContDiff ℝ ∞ (fun w : ℂ => r⁻¹ • w) := by fun_prop
  have S := localD A h
  constructor
  · filter_upwards [C.continuous.continuousAt.eventually S] with w e
    have t : ContDiffAt ℝ ∞ (fun _ : ℂ => r) w := contDiffAt_const
    exact t.smul (e.comp w C.contDiffAt)
  have H := ((S.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r⁻¹)).const_smul r
  rw [show fderiv ℝ (zoom r a) z = _ from H.fderiv]
  exact (nz p).comp ((J _ h).comp (nz (inv_ne_zero p)))

theorem zoomJ {U V : Set ℂ} (p : r ≠ 0) (A : InjOn a U)
    (h : ∀ z ∈ V, r⁻¹ • z ∈ U) : InjOn (zoom r a) V := by
  intro z hz w hw e
  exact nz (inv_ne_zero p) (A (h z hz) (h w hw) (nz p e))

theorem normS (p : 0 < r) (z : ℂ) : ‖r • z‖ = r*‖z‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos p]

theorem up (p : r ∈ Ioo (0:ℝ) 1) {z} (h : z ∈ circle1) : r • z ∈ annulus r := by
  simp [annulus,abs_of_pos p.1,show ‖z‖ = 1 from h,p.2.le]

theorem innerKnot : Rim_Stmt := by
  intro k l r a L H
  have m (z) (p : z ∈ circle1) : (r⁻¹)⁻¹ • z ∈ annulus r := by
    rw [inv_inv]
    exact up H.range p
  have R := fun z h => zoomD (inv_ne_zero H.range.1.ne') H.smooth H.immersion (m z h)
  refine ⟨ofLocal (fun _ p => (R _ p).1),?_,
    zoomJ (inv_ne_zero H.range.1.ne') H.inj m,?_⟩
  · intro z p
    have u : zoom r⁻¹ a z ∈ l '' circle1 := H.inner ▸ mem_image_of_mem _ p
    obtain ⟨w,q,e⟩ := u
    exact e ▸ L.round q
  intro z p h
  exact cnz p ((mul_eq_zero.mp ((R _ p).2 (h.trans (map_zero _).symm))).resolve_left I_ne_zero)

theorem down {z : ℂ} (p : 0 < r) (h : ‖z‖ ≤ r) : r⁻¹ • z ∈ disk2 := by
  rw [disk2,mem_ofPred_eq,normS (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_one]
  exact h

theorem low {z : ℂ} (p : 0 < r) (h : ‖z‖ = r) : r⁻¹ • z ∈ circle1 := by
  rw [circle1,mem_ofPred_eq,normS (inv_pos.mpr p),h,inv_mul_cancel₀ p.ne']

theorem capWide : Cap_Stmt := by
  intro k l r a d K H D e
  have rp := H.range.1
  have outside {z : ℂ} (p : r < ‖z‖) : attach r d a =ᶠ[𝓝 z] a := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds p)] with w q
    exact ite_eq_left q
  have inside {z : ℂ} (p : ‖z‖ ≤ r) : attach r d a =ᶠ[𝓝 z] zoom r d := by
    rcases lt_or_eq_of_le p with q|q
    · filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds q)] with w h
      exact ite_eq_right h.not_gt
    have c : Continuous (fun y : ℂ => r⁻¹ • y) := by fun_prop
    filter_upwards [c.continuousAt.eventually (e _ (low rp q))] with w f
    unfold attach
    split
    · rw [zoom,f,zoom,inv_inv,smul_inv_smul₀ rp.ne',smul_inv_smul₀ rp.ne']
    rfl
  have rim : EqOn (attach r d a) a circle1 :=
    fun _ hz => (outside (H.range.2.trans_eq (Eq.symm hz))).self_of_nhds
  have J := zoomJ rp.ne' D.injective (show ∀ z ∈ {w : ℂ | ‖w‖ ≤ r}, r⁻¹ • z ∈ disk2 from
    fun _ p => down rp p)
  have L {z : ℂ} (p : ‖z‖ ≤ r) : radiusSq (attach r d a z) ≤ r^2 := by
    rw [(inside p).self_of_nhds,zoom,scaleRad]
    exact mul_le_of_le_one_right (sq_nonneg _) (D.inside (down rp p))
  have U {z} (p : z ∈ disk2) (q : r < ‖z‖) : r^2 < radiusSq (attach r d a z) := by
    rw [(outside q).self_of_nhds]
    exact H.lower _ ⟨q.le,p⟩ q
  have M {z} (p : z ∈ circle1) : radiusSq (attach r d a z) = 1 := by
    have g : attach r d a z ∈ k '' circle1 := by
      rw [← H.outer, rim p]
      exact mem_image_of_mem _ p
    obtain ⟨w,v,j⟩ := g
    rw [← j]
    exact K.round v
  have T {z : ℂ} (p : ‖z‖ < 1) : radiusSq (attach r d a z) < 1 := by
    rcases le_or_gt ‖z‖ r with u|u
    · exact (L u).trans_lt (by nlinarith [H.range.2])
    rw [(outside u).self_of_nhds]
    exact H.upper _ ⟨u.le,p.le⟩ p
  refine ⟨ofLocal ?_,?_,?_,?_,?_,rim.image_eq.trans H.outer⟩
  · intro z p
    rcases le_or_gt ‖z‖ r with u|u
    · filter_upwards [(zoomD rp.ne' D.smooth D.immersion (down rp u)).1,
        eventually_eventually_nhds.mpr (inside u)] with w i j
      exact i.congr_of_eventuallyEq j
    filter_upwards [localD H.smooth (show z ∈ annulus r from ⟨u.le,p⟩),
      eventually_eventually_nhds.mpr (outside u)] with w i j
    exact i.congr_of_eventuallyEq j
  · intro x p y q g
    rcases le_or_gt ‖x‖ r with u|u <;> rcases le_or_gt ‖y‖ r with v|v
    · rw [(inside u).self_of_nhds,(inside v).self_of_nhds] at g
      exact J u v g
    · exact ((U q v).not_ge ((congrArg radiusSq g.symm).trans_le (L u))).elim
    · exact ((U p u).not_ge ((congrArg radiusSq g).trans_le (L v))).elim
    rw [(outside u).self_of_nhds,(outside v).self_of_nhds] at g
    exact H.inj ⟨u.le,p⟩ ⟨v.le,q⟩ g
  · intro z p
    rcases le_or_gt ‖z‖ r with u|u
    · rw [(inside u).fderiv_eq]
      exact (zoomD rp.ne' D.smooth D.immersion (down rp u)).2
    rw [(outside u).fderiv_eq]
    exact H.immersion z ⟨u.le,p⟩
  · intro z p
    rcases lt_or_eq_of_le (show ‖z‖ ≤ 1 from p) with u|u
    · exact (T u).le
    exact (M u).le
  intro z p
  exact ⟨fun h => (show ‖z‖ ≤ 1 from p).eq_of_not_lt (fun u => (T u).ne h),fun t => M t⟩

theorem smoothWide : Smooth_Stmt := by
  rintro k l r a K L H j ⟨d,D⟩
  have J := innerKnot L H
  have b : Disk (zoom r⁻¹ a) d := {D with rim := D.rim.trans H.inner.symm}
  obtain ⟨f,G,t⟩ := Frontier.RudolphClassical7Adjust.change J b _ ⟨J.smooth,fun _ _ => rfl,j⟩
  exact ⟨_,capWide K H G t⟩

end Frontier.RudolphClassical7Wide
end

