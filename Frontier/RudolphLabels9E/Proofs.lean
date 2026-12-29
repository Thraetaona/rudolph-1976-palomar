module

public import Frontier.RudolphLabels9E.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Set Topology Filter
open scoped Classical OnePoint unitInterval
open Frontier.RudolphPhase Frontier.RudolphPatternChart Frontier.RudolphSingular
  Frontier.RudolphTiles8Sphere Frontier.RudolphTiles8Lift Frontier.RudolphTiles8Pair
  Frontier.RudolphStar8 Frontier.RudolphFold8 Frontier.RudolphMesh8 Frontier.RudolphBridge8
  Frontier.RudolphCount8 Frontier.RudolphCaps5Glue
namespace Frontier.RudolphLabels9

variable {Z ι : Type} [TopologicalSpace Z]
    {f : C(Z,R)} {w : Z ≃ₜ Z} {A B u : Equiv.Perm ι} {p n : ι → Tri Z}
    {d e : Tri R} {h : C(R,Δ2)}

theorem hold (H : Atlas d e h) (both : Both A B p n) (c : Mark) (i : ι) :
    onVertex p h c (corner A B c i) = onVertex p h c i := by
  cases c with
  | one =>
    rw [onVertex,onVertex,pointAt,H.one]
    have eq : n (A i) oneV = p (A.symm (A i)) oneV := ContinuousMap.congr_fun (both (A i)).2.1 0
    rw [Equiv.symm_apply_apply] at eq
    exact Eq.trans (ContinuousMap.congr_fun (both (A i)).1 1).symm eq
  | pole =>
    rw [onVertex,onVertex,pointAt,H.pole]
    have e₁ : n ((A*B) i) infV = p (A.symm ((A*B) i)) infV :=
      ContinuousMap.congr_fun (both ((A*B) i)).2.1 1
    have e₂ : n ((A*B) i) infV = p ((A*B).symm ((A*B) i)) infV :=
      ContinuousMap.congr_fun (both ((A*B) i)).2.2 1
    rw [Equiv.Perm.mul_apply,Equiv.symm_apply_apply] at e₁
    rw [Equiv.symm_apply_apply] at e₂
    exact e₁.symm.trans e₂
  | zero =>
    rw [onVertex,onVertex,pointAt,H.zero]
    have eq : n ((A*B) i) zeroV = p ((A*B).symm ((A*B) i)) zeroV :=
      ContinuousMap.congr_fun (both ((A*B) i)).2.2 0
    rw [Equiv.symm_apply_apply] at eq
    exact Eq.trans (ContinuousMap.congr_fun (both ((A*B) i)).1 0).symm eq

theorem sendTo (H : Atlas d e h) (fp : Faces f d p) (fn : Faces f e n)
    (both : Both A B p n) (c : Mark) (i : ι) : f (onVertex p h c i) = pointAt c := by
  rw [onVertex,fp.1]
  cases c with
  | one => exact (H.above 1 (by simp)).symm
  | zero => exact (H.above 0 (by simp)).symm
  | pole =>
    rcases H.fold.2.2.1 ∞ with eq|eq
    · exact eq.symm
    change d (h ∞) = ∞
    have same : n i infV = p (A.symm i) infV := ContinuousMap.congr_fun (both i).2.1 1
    apply Eq.trans _ eq.symm
    rw [H.pole,← fp.1 (A.symm i),← fn.1 i,same]

def sweepAngle (c : Mark) (m : ℕ) (t : I) := cis (sense (forward c) ((t:ℝ) / m))

theorem turnLift (c : Mark) {m : ℕ} (hm : 0 < m) (t : I) :
    sweepAngle c m t ^ m = cis (sense (forward c) (t:ℝ)) := by
  unfold sweepAngle
  rw [turn_pow]
  congr 1
  have h : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold sense; split <;> field_simp

theorem localStep {r : ℝ} (a : 0 < r) (b : r < 1)
    (cov : IsCoveringMapOn f ordinary) (H : Atlas d e h) (fp : Faces f d p) (fn : Faces f e n)
    (both : Both A B p n) (c : Mark) (g : Core → Z) (hg : Continuous g)
    {m : ℕ} (hm : 0 < m) {α : ℂ} {ε : ℝ}
    (law : ∀ z : Core, z ≠ zero → ‖z.val‖ < ε → f (g z) = (atMark c (α * z.val^m) : R))
    (z : Core) (hz : ‖z.val‖ < ε) (pw : α * z.val^m = (r:ℂ))
    (i : ι) (start : g z = p i (h (around c r 0))) :
    g (rotate (step (forward c) m) z) = p (corner A B c i) (h (around c r 0)) := by
  let path : C(I,Z) := ⟨fun t => g (rotate (sweepAngle c m t) z),by
    apply hg.comp
    unfold rotate sweepAngle sense
    split <;> fun_prop⟩
  have eq (t : I) : f (path t) = around c r t := by
    let q := sweepAngle c m t
    have hq : ‖(rotate q z).val‖ = ‖z.val‖ := by simp [rotate]
    have nz : rotate q z ≠ zero := by
      intro h
      rw [h,show zero.val = 0 from rfl,norm_zero] at hq
      have vz := norm_eq_zero.mp hq.symm
      rw [vz,zero_pow hm.ne',mul_zero] at pw
      exact a.ne (by exact_mod_cast pw)
    change f (g (rotate q z)) = _
    rw [law _ nz (hq.trans_lt hz)]
    have pk : α * (rotate q z).val^m = (r:ℂ) * (cis (sense (forward c) (t:ℝ)):ℂ) := by
      change α * ((q:ℂ)*z.val)^m = _
      rw [mul_pow,← Circle.coe_pow,show q^m = _ from turnLift c hm t,← pw]
      ring
    rw [pk]; rfl
  have q0 : sweepAngle c m 0 = 1 := by
    unfold sweepAngle sense;split <;> simp [cis_zero]
  exact transit cov H fp fn both a b c path eq i (by
    change g (rotate _ z) = _
    rw [q0,show rotate 1 z = z by apply Subtype.ext; simp [rotate]]
    exact start)

theorem orbit : Orbit_Stmt := by
  intro Z ι _ _ _ f w A B u p n d e h cov H fp fn both action c
  have wr (i : ι) (t) : w (p (u i) t) = p i t := by
    have eq := action (u i)
    rw [Equiv.symm_apply_apply] at eq
    exact ContinuousMap.congr_fun eq _
  constructor
  · rintro i ⟨j,hj⟩
    have powers (k : ℕ) : onVertex p h c ((corner A B c ^ k) i) = onVertex p h c i := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,hold H both,ih]
    refine ⟨?_,sendTo H fp fn both c i⟩
    have eq : w (onVertex p h c (u i)) = onVertex p h c i := wr i _
    rwa [hj,powers] at eq
  intro g θ hg G rot
  obtain ⟨ne,r,m,a,ε,z,hr,hr',hm,ha,law,inj,coords⟩ := incidence H fp hg G
  let S := incident p h c (g zero)
  have mem (i : ι) : i ∈ S ↔ onVertex p h c i = g zero := by simp [S,incident,onVertex]
  refine (wheel (corner A B c) u S θ (forward c) m (fun i => (z i).val)
    ((r:ℂ)/a) hm (div_ne_zero (by exact_mod_cast hr.ne') ha) ne inj ?_ ?_ ?_).2
  · intro i hi
    apply (eq_div_iff ha).mpr
    rw [mul_comm];exact (coords i hi).2.1
  · intro i hi
    have hj := (mem (corner A B c i)).mpr ((hold H both _ _).trans ((mem i).mp hi))
    obtain ⟨smallZ,pw,start⟩ := coords i hi
    have eq := localStep hr hr' cov H fp fn both c g hg.continuous hm law (z i) smallZ pw i start
    have endpt := hg.injective ((coords _ hj).2.2.trans eq.symm)
    exact ⟨hj,congrArg Subtype.val endpt⟩
  intro i hi
  have fixed : w (g zero) = g zero := by
    rw [rot,show rotate (cis θ) zero = zero by apply Subtype.ext; simp [rotate,zero]]
  have hj : u i ∈ S := by
    apply (mem _).mpr
    apply w.injective
    rw [fixed]
    exact (wr i _).trans ((mem i).mp hi)
  have eq : g (rotate (cis θ) (z (u i))) = g (z i) := by
    rw [← rot,(coords _ hj).2.2,(coords _ hi).2.2,wr]
  have e : (cis θ:ℂ) * (z (u i)).val = (z i).val := congrArg Subtype.val (hg.injective eq)
  refine ⟨hj,?_⟩
  rw [cis_neg,Circle.coe_inv,← e,inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

end Frontier.RudolphLabels9
end
