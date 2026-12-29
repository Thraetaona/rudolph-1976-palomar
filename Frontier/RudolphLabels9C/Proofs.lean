module

public import Frontier.RudolphLabels9C.Statements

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

variable {Z ι : Type} [TopologicalSpace Z] {f : C(Z,R)}
    {d e : Tri R} {h : C(R,Δ2)} {A B : Equiv.Perm ι} {p n : ι → Tri Z}
    {r : ℝ}

theorem small {z : ℂ} (c : Mark) (nz : z ≠ 0) (hz : ‖z‖ < 1) :
    (atMark c z : R) ∈ ordinary := by
  have n₁ : z ≠ 1 := by rintro rfl; simp at hz
  have n₂ : z ≠ -1 := by rintro rfl; simp at hz
  refine ⟨fun h => ?_,fun h => ?_,OnePoint.coe_ne_infty _⟩
  · have eq := OnePoint.coe_injective h
    cases c with
    | one => exact n₂ (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans eq))
    | pole => exact inv_ne_zero nz eq
    | zero => exact nz eq
  have eq := OnePoint.coe_injective h
  cases c with
  | one => exact nz ((add_eq_left.mp eq))
  | pole => exact n₁ (inv_eq_one.mp eq)
  | zero => exact n₁ eq

theorem arcOrd (a : 0 < r) (b : r < 1) (c : Mark) (t : ℝ) : around c r t ∈ ordinary := by
  apply small
  · exact mul_ne_zero (by exact_mod_cast a.ne') (Circle.coe_ne_zero _)
  simpa [norm_mul,abs_of_pos a]

theorem posRay (c : Mark) (r : ℝ) : around c r 0 = (atMark c r : R) := by
  cases c <;> simp [around,forward,sense,cis_zero]

theorem negRay (c : Mark) (r : ℝ) : around c r (1/2) = (atMark c (-r) : R) := by
  have e : (cis (1/2):ℂ) = -1 := by
    change (Circle.exp ((1/2)*(2*Real.pi)):ℂ) = -1
    rw [show (1/2)*(2*Real.pi) = Real.pi by ring,Circle.coe_exp,Complex.exp_pi_mul_I]
  rw [one_div] at e
  cases c <;> simp [around,forward,sense,cis_neg,Circle.coe_inv,e]

theorem closeRay (c : Mark) (r : ℝ) : around c r 1 = around c r 0 := by
  have e : cis 1 = 1 := by simpa using cis_int 1
  rw [posRay]
  cases c <;> simp [around,forward,sense,cis_neg,e]

def leftHalf : C(I,I) :=
  ⟨fun t => ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,by fun_prop⟩
def rightHalf : C(I,I) :=
  ⟨fun t => ⟨(1+(t:ℝ))/2,by constructor <;> linarith [t.property.1,t.property.2]⟩,by fun_prop⟩
theorem ends : leftHalf 0 = 0 ∧ leftHalf 1 = rightHalf 0 ∧ rightHalf 1 = 1 := by
  simp [leftHalf,rightHalf]

theorem halves (a : 0 < r) (t : I) :
    let z := fun c x => atMark c ((r:ℂ) * (cis (sense (forward c) x) : ℂ))
    (z .one (leftHalf t)).im ≤ 0 ∧ 0 ≤ (z .one (rightHalf t)).im ∧
    0 ≤ (z .pole (leftHalf t)).im ∧ (z .pole (rightHalf t)).im ≤ 0 ∧
    0 ≤ (z .zero (leftHalf t)).im ∧ (z .zero (rightHalf t)).im ≤ 0 := by
  have hs : 0 ≤ (cis ((leftHalf t):ℝ):ℂ).im := by
    change 0 ≤ (Circle.exp (((t:ℝ)/2)*(2*Real.pi)):ℂ).im
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · have := t.property.1; positivity
    nlinarith [mul_le_mul_of_nonneg_right t.property.2 Real.pi_pos.le]
  have hr : (cis ((rightHalf t):ℝ):ℂ) = -(cis ((leftHalf t):ℝ):ℂ) := by
    have e : (cis (1/2):ℂ) = -1 := by
      change (Circle.exp ((1/2)*(2*Real.pi)):ℂ) = -1
      rw [show (1/2)*(2*Real.pi) = Real.pi by ring,Circle.coe_exp,Complex.exp_pi_mul_I]
    rw [show ((rightHalf t):ℝ) = 1/2 + (leftHalf t:ℝ) by
          change (1+(t:ℝ))/2 = 1/2 + (t:ℝ)/2; ring,
        cis_add,Circle.coe_mul,e,neg_one_mul]
  simp only [atMark,forward,sense,Bool.false_eq_true,ite_false,ite_true,
    cis_neg,Circle.coe_inv_eq_conj,hr,Complex.add_im,Complex.one_im,zero_add,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.conj_im,Complex.neg_im,neg_neg,Complex.inv_im]
  have g := mul_nonneg a.le hs
  have k := mul_nonpos_of_nonneg_of_nonpos a.le (neg_nonpos.mpr hs)
  exact ⟨k,g,div_nonneg (neg_nonneg.mpr k) (Complex.normSq_nonneg _),
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr g) (Complex.normSq_nonneg _),g,k⟩

theorem track (cov : IsCoveringMapOn f ordinary) {m : Tri R} {s : ι → Tri Z}
    (face : Faces f m s) (g : C(I,Z)) (j : C(I,I))
    (ord : ∀ t, f (g (j t)) ∈ ordinary) (side : ∀ t, f (g (j t)) = m (h (f (g (j t)))))
    (i : ι) (start : g (j 0) = s i (h (f (g (j 0))))) :
    g (j 1) = s i (h (f (g (j 1)))) := by
  let _ := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let _ := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace ℝ
  let L := f.comp (g.comp j)
  have uni := cov.existsUnique_continuousMap_lifts L (a₀ := 0)
    (e₀ := g (j 0)) rfl ord
  have eq : g.comp j = (s i).comp (h.comp L) :=
    uni.unique ⟨rfl,rfl⟩ ⟨start.symm,funext fun t => (face.1 i _).trans (side t).symm⟩
  exact ContinuousMap.congr_fun eq 1

theorem match01 (H : Atlas d e h) (face : Both A B p n)
    {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) (i : ι) : n i (axis h t) = p i (axis h t) := by
  have r : axis h t = j₁ (axis h t).val.1 := deltaExt rfl ((axes H t).1 a b)
  rw [r]
  exact ContinuousMap.congr_fun (face i).1 _

theorem match12 (H : Atlas d e h) (face : Both A B p n)
    {t : ℝ} (a : 1 ≤ t) (i : ι) : n i (axis h t) = p (A.symm i) (axis h t) := by
  have r : axis h t = j₂ (axis h t).val.2 := deltaExt ((axes H t).2.1 a) rfl
  rw [r]
  exact ContinuousMap.congr_fun (face i).2.1 _

theorem match02 (H : Atlas d e h) (face : Both A B p n)
    {t : ℝ} (a : t ≤ 0) (i : ι) : n i (axis h t) = p ((A*B).symm i) (axis h t) := by
  have r : axis h t = j₃ (axis h t).val.2 := deltaExt ((axes H t).2.2 a) rfl
  rw [r]
  exact ContinuousMap.congr_fun (face i).2.2 _

theorem transit : Transit_Stmt := by
  intro Z ι _ f d e h A B p n cov H fp fn face r a b c g gr i start
  have mid : ((rightHalf 0):ℝ) = 1/2 := by simp [rightHalf]
  have first {m : Tri R} {s : ι → Tri Z} (fs : Faces f m s) (j : ι)
      (top : ∀ t : I, around c r (leftHalf t) = m (h (around c r (leftHalf t))))
      (hj : g 0 = s j (h (around c r 0))) :
      g (rightHalf 0) = s j (h (around c r (1/2))) := by
    have e := track (h := h) cov fs g leftHalf (fun t => by rw [gr]; exact arcOrd a b c _)
      (fun t => by rw [gr]; exact top t) j (by rw [gr,ends.1];exact hj)
    rw [gr,ends.2.1,mid] at e
    exact e
  have second {m : Tri R} {s : ι → Tri Z} (fs : Faces f m s) (j : ι)
      (top : ∀ t : I, around c r (rightHalf t) = m (h (around c r (rightHalf t))))
      (hj : g (rightHalf 0) = s j (h (around c r (1/2)))) :
      g 1 = s j (h (around c r 0)) := by
    have e := track (h := h) cov fs g rightHalf (fun t => by rw [gr]; exact arcOrd a b c _)
      (fun t => by rw [gr]; exact top t) j (by rw [gr,mid]; exact hj)
    rw [gr,ends.2.2,show ((1:I):ℝ) = 1 from rfl,closeRay] at e
    exact e
  cases c with
  | one =>
    have R₀ : h (around .one r 0) = axis h (1+r) := by simp [posRay,axis,atMark]
    have R₁ : h (around .one r (1/2)) = axis h (1-r) := by
      rw [negRay]; simp [axis,atMark,sub_eq_add_neg]
    have k := first fn (A i) (fun t => H.below _ (halves a t).1) (by
      rw [R₀,match12 H face (by linarith),Equiv.symm_apply_apply,← R₀]; exact start)
    apply second fp (A i) (fun t => H.above _ (halves a t).2.1)
    rw [k,R₁,match01 H face (by linarith) (by linarith)]
  | pole =>
    have R₀ : h (around .pole r 0) = axis h r⁻¹ := by simp [posRay,axis,atMark]
    have R₁ : h (around .pole r (1/2)) = axis h (-r⁻¹) := by
      rw [negRay]; simp [axis,atMark]
    have k := first fp i (fun t => H.above _ (halves a t).2.2.1) start
    have h₁ := second fn ((A*B) i) (fun t => H.below _ (halves a t).2.2.2.1) (by
      rw [k,R₁,match02 H face (by exact neg_nonpos.mpr (inv_pos.mpr a).le),
        Equiv.symm_apply_apply])
    rw [R₀,match12 H face (one_le_inv₀ a |>.mpr b.le),Equiv.Perm.mul_apply,
        Equiv.symm_apply_apply,← R₀] at h₁
    exact h₁
  | zero =>
    have R₀ : h (around .zero r 0) = axis h r := by simp [posRay,axis,atMark]
    have R₁ : h (around .zero r (1/2)) = axis h (-r) := by rw [negRay]; simp [axis,atMark]
    have k := first fp i (fun t => H.above _ (halves a t).2.2.2.2.1) start
    have h₁ := second fn ((A*B) i) (fun t => H.below _ (halves a t).2.2.2.2.2) (by
      rw [k,R₁,match02 H face (neg_nonpos.mpr a.le),Equiv.symm_apply_apply])
    rw [R₀,match01 H face a.le b.le,← R₀] at h₁
    exact h₁

end Frontier.RudolphLabels9
end
