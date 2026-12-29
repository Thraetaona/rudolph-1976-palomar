module

public import Frontier.RudolphAnnulus8B.Statements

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
open Frontier.RudolphAnnulus8A
namespace Frontier.RudolphAnnulus8B

variable {r s : ℝ} {k l a : Loop} {z : ℂ} {x : E}

theorem swapDN (p : 0 < r) (n : z ≠ 0) : ‖swapD r z‖ = r / ‖z‖ := by
  have h := norm_pos_iff.mpr n
  rw [swapD,normSq_eq_norm_sq,normS (by positivity)]
  field_simp

theorem swapDM (p : r ∈ Ioo (0:ℝ) 1) (h : z ∈ annulus r) :
    swapD r z ∈ annulus r ∧ (r < ‖z‖ → ‖swapD r z‖ < 1) ∧ (‖z‖ < 1 → r < ‖swapD r z‖) := by
  have n := nzA p.1 h
  have q := norm_pos_iff.mpr n
  change (r ≤ ‖swapD r z‖ ∧ ‖swapD r z‖ ≤ 1) ∧ _
  rw [swapDN p.1 n]
  refine ⟨⟨(le_div_iff₀ q).mpr (mul_le_of_le_one_right p.1.le h.2),
    (div_le_one q).mpr h.1⟩,fun l => (div_lt_one q).mpr l,?_⟩
  exact fun l => (lt_div_iff₀ q).mpr (mul_lt_of_lt_one_right p.1 l)

theorem swapEN (p : 0 < r) (n : 0 < radiusSq x) : radiusSq (swapE r x) = r^2 / radiusSq x := by
  rw [swapE,scaleRad]
  field_simp

theorem swapDD (p : 0 < r) (n : z ≠ 0) : swapD r (swapD r z) = z := by
  have h := norm_pos_iff.mpr n
  rw [swapD, normSq_eq_norm_sq, swapDN p n,swapD,normSq_eq_norm_sq,smul_smul,
    show r/(r/‖z‖)^2*(r/‖z‖^2) = 1 by field_simp,one_smul]

theorem swapEE (p : 0 < r) (n : 0 < radiusSq x) : swapE r (swapE r x) = x := by
  rw [swapE,swapEN p n,swapE,smul_smul,show r/(r^2/radiusSq x)*(r/radiusSq x) = 1 by
    field_simp,one_smul]

theorem sD (r : ℝ) (n : z ≠ 0) : ContDiffAt ℝ ∞ (swapD r) z :=
  (contDiffAt_const.div nsmooth.contDiffAt (by rw [normSq_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr n))).smul contDiffAt_id

theorem sE (r : ℝ) (n : 0 < radiusSq x) : ContDiffAt ℝ ∞ (swapE r) x :=
  (contDiffAt_const.div rsmooth.contDiffAt n.ne').smul contDiffAt_id

theorem invRank {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → X} {y : X} (h : ContDiffAt ℝ ∞ f y) (g : ContDiffAt ℝ ∞ f (f y))
    (i : f ∘ f =ᶠ[𝓝 y] id) : Function.Injective (fderiv ℝ f y) := by
  have d := fderiv_comp y (g.differentiableAt (by simp)) (h.differentiableAt (by simp))
  rw [i.fderiv_eq,fderiv_id] at d
  exact Function.LeftInverse.injective (g := fderiv ℝ f (f y))
    (fun v => DFunLike.congr_fun d.symm v)

theorem outRad (K : Knot k) (H : Direct k l r a) (h : z ∈ circle1) :
    radiusSq (a z) = 1 := by rw [H.2.1 h]; exact K.round h

theorem bd (K : Knot k) (L : Knot l) (H : Direct k l r a) (h : z ∈ annulus r) :
    r^2 ≤ radiusSq (a z) ∧ radiusSq (a z) ≤ 1 := by
  constructor
  · rcases lt_or_eq_of_le h.1 with e|e
    · exact (H.1.lower _ h e).le
    exact (base L H.1 e.symm).ge
  rcases lt_or_eq_of_le h.2 with e|e
  · exact (H.1.upper _ h e).le
  exact (outRad K H e).le

theorem rotate : Turn_Stmt := by
  intro k l r a K L H
  have q := H.1.range
  have p := q.1
  have m := fun {z} h => swapDM (z := z) q h
  have v := fun {z} h => pos L H.1 (m (z := z) h).1
  have c (z) (h : z ∈ annulus r) : ContDiffAt ℝ ∞ (a ∘ swapD r) z :=
    (localD H.1.smooth (m h).1).self_of_nhds.comp z (sD r (nzA p h))
  refine make q (ofLocal ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · intro z h
    have w : ContinuousAt (radiusSq ∘ a ∘ swapD r) z :=
      rsmooth.continuous.continuousAt.comp (c z h).continuousAt
    filter_upwards [eventually_ne_nhds (nzA p h),
      (sD r (nzA p h)).continuousAt.eventually (localD H.1.smooth (m h).1),
      w.eventually (lt_mem_nhds (v h))] with y n d g
    exact (sE r g).comp y (d.comp y (sD r n))
  · intro z b y d e
    have j := congrArg (swapE r) e
    unfold turn at j
    rw [swapEE p (v b),swapEE p (v d)] at j
    have o := congrArg (swapD r) (H.1.inj (m b).1 (m d).1 j)
    rwa [swapDD p (nzA p b),swapDD p (nzA p d)] at o
  · intro z h
    have n := nzA p h
    have d := invRank (sD r n) (sD r (nzA p (m h).1))
      ((eventually_ne_nhds n).mono fun _ u => swapDD p u)
    have w : 0 < radiusSq (swapE r (a (swapD r z))) := by
      rw [swapEN p (v h)]
      exact div_pos (sq_pos_of_pos p) (v h)
    have e := invRank (sE r (v h)) (sE r w)
      ((rsmooth.continuous.continuousAt.eventually (lt_mem_nhds (v h))).mono fun _ u => swapEE p u)
    change Function.Injective (fderiv ℝ (swapE r ∘ (a ∘ swapD r)) z)
    rw [fderiv_comp z (f := a ∘ swapD r) ((sE r (v h)).differentiableAt (by simp)) ((c z h).differentiableAt (by simp)),
      fderiv_comp _ ((localD H.1.smooth (m h).1).self_of_nhds.differentiableAt (by simp))
        ((sD r n).differentiableAt (by simp))]
    exact e.comp ((H.1.immersion _ (m h).1).comp d)
  · intro z h j
    rw [turn,swapEN p (v h),lt_div_iff₀ (v h)]
    exact mul_lt_of_lt_one_right (sq_pos_of_pos p) (H.1.upper _ (m h).1 ((m h).2.1 j))
  · intro z h j
    rw [turn,swapEN p (v h),div_lt_one (v h)]
    exact H.1.lower _ (m h).1 ((m h).2.2 j)
  · intro z h
    have y : radiusSq (l z) = 1 := L.round h
    have t : swapD r z = r • z := by
      rw [swapD,normSq_eq_norm_sq,show ‖z‖ = 1 from h,one_pow,div_one]
    rw [turn,t,H.2.2 _ h,swapE,scaleRad,y,smul_smul,show r/(r^2*1)*r = 1 by field_simp,one_smul]
  intro z h
  have u : swapD r (r • z) = z := by
    rw [swapD,normSq_eq_norm_sq,normS p,show ‖z‖ = 1 from h,mul_one,smul_smul,
      show r/r^2*r = 1 by field_simp,one_smul]
  rw [turn,u,swapE,outRad K H h,div_one,H.2.1 h]

theorem straight : Straight_Stmt := by
  intro k r s a K p t H z h
  have n : z ≠ 0 := norm_pos_iff.mp (h.symm ▸ div_pos p t)
  have e : ‖swapD r z‖ = s := by rw [swapDN p n,h]; field_simp
  filter_upwards [eventually_ne_nhds n,(sD r n).continuousAt.eventually (H _ e)] with y m f
  have Q : radiusSq (cone k (swapD r y)) = ‖swapD r y‖^2 := roundSweep (constant K) (show swapD r y ≠ 0 by
    rw [← norm_pos_iff,swapDN p m];exact div_pos p (norm_pos_iff.mpr m))
  rw [turn,f,swapE,Q,swapDN p m,
    swapD,normSq_eq_norm_sq,cscale k (div_pos p (sq_pos_of_pos (norm_pos_iff.mpr m))),
    smul_smul,show r/(r/‖y‖)^2*(r/‖y‖^2) = 1 by have j := norm_pos_iff.mpr m;field_simp,one_smul]

theorem symm : Symm_Stmt := by
  rintro k l K L ⟨_,_,H⟩
  exact ⟨_,_,rotate K L H⟩

end Frontier.RudolphAnnulus8B
end
