module

public import Frontier.RudolphHandles5Metric.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1700000

noncomputable section
namespace Frontier.RudolphHandles5Metric
open Frontier.RudolphXHodge
open scoped Classical
variable {H : Type} [AddCommGroup H] [Module ℝ H]
  {ω : LinearMap.BilinForm ℝ H} {U : Module.End ℝ H} {L : Submodule ℝ H}

theorem average : Average_Stmt := by
  intro H _ _ _ U m hm ord
  let b := Module.finBasis ℝ H
  let p : LinearMap.BilinForm ℝ H := LinearMap.mk₂ ℝ
    (fun x y => ∑ i, b.coord i x * b.coord i y)
    (by intros; simp only [map_add,add_mul,Finset.sum_add_distrib])
    (by intros; simp only [map_smul,smul_eq_mul,mul_assoc,Finset.mul_sum])
    (by intros; simp only [map_add,mul_add,Finset.sum_add_distrib])
    (by intros; simp only [map_smul,smul_eq_mul,Finset.mul_sum]; apply Finset.sum_congr rfl
        intro i _;ring)
  have positive (x : H) (ne : x ≠ 0) : 0 < p x x := by
    have nz : ∃ i, b.coord i x ≠ 0 := by
      by_contra! h
      apply ne
      apply b.ext_elem
      intro i
      change b.coord i x = b.coord i 0
      rw [h,map_zero]
    obtain ⟨i,hi⟩ := nz
    change 0 < ∑ j, b.coord j x * b.coord j x
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  have nonneg (x : H) : 0 ≤ p x x := by
    by_cases e : x = 0
    · rw [e,map_zero]
    exact (positive x e).le
  refine ⟨∑ i ∈ Finset.range m, p.comp (U^i) (U^i),?_,?_,?_⟩
  · intro x y
    simp only [LinearMap.BilinForm.sum_apply,LinearMap.BilinForm.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, b.coord j ((U^i) x) * b.coord j ((U^i) y)) =
      ∑ j, b.coord j ((U^i) y) * b.coord j ((U^i) x)
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro x ne
    simp only [LinearMap.BilinForm.sum_apply,LinearMap.BilinForm.comp_apply]
    exact Finset.sum_pos' (fun _ _ => nonneg _) ⟨0,Finset.mem_range.mpr hm,
      by rw [pow_zero,Module.End.one_apply];exact positive x ne⟩
  intro x y
  let f (i : ℕ) := p ((U^i) x) ((U^i) y)
  have he : f m = f 0 := by simp only [f,ord,pow_zero]
  have shift := (Finset.sum_range_succ' f m).symm.trans (Finset.sum_range_succ f m)
  rw [he] at shift
  simpa only [LinearMap.BilinForm.sum_apply,LinearMap.BilinForm.comp_apply,f,pow_succ,
    Module.End.mul_apply] using add_right_cancel shift

lemma solve [FiniteDimensional ℝ H] (A B : LinearMap.BilinForm ℝ H) (U : Module.End ℝ H)
    (nd : A.Nondegenerate) (a : ∀ x y, A (U x) (U y) = A x y)
    (b : ∀ x y, B (U x) (U y) = B x y) :
    ∃ K : Module.End ℝ H, (∀ x y, A (K x) y = B x y) ∧ ∀ x, U (K x) = K (U x) := by
  let K := (A.toDual nd).symm.toLinearMap.comp (B : H →ₗ[ℝ] Module.Dual ℝ H)
  have read (x y) : A (K x) y = B x y := by
    rw [← LinearMap.BilinForm.toDual_def nd]
    exact DFunLike.congr_fun ((A.toDual nd).apply_symm_apply (B x)) y
  have inj : Function.Injective U := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply nd.1
    intro y
    rw [← a,hx,map_zero,LinearMap.zero_apply]
  refine ⟨K,read,?_⟩
  intro x
  apply sub_eq_zero.mp
  apply nd.1
  intro y
  obtain ⟨z,rfl⟩ := LinearMap.surjective_of_injective inj y
  rw [map_sub,LinearMap.sub_apply,a,read,read,b,sub_self]

theorem partner : Partner_Stmt := by
  intro H _ _ _ ω U L h nd skew keep lag s inv
  obtain ⟨K,kp,ku⟩ := solve ω h U nd keep inv.fixed
  let J := K.domRestrict L
  let v := U.restrict s
  let g := h.restrict L
  have gp (x : L) (nx : x ≠ 0) : 0 < g x x :=
    inv.pos x.val (fun ex => nx (Subtype.ext ex))
  have gd : g.Nondegenerate := by
    constructor
    · intro x h
      by_contra ne
      exact (gp x ne).ne' (h x)
    intro x h
    by_contra ne
    exact (gp x ne).ne' (h x)
  let B := ((1/2:ℝ) • ω.comp J J : LinearMap.BilinForm ℝ L)
  have value (y z : L) : B y z = (1/2:ℝ) * ω (K y.val) (K z.val) := rfl
  have binv (y z) : B (v y) (v z) = B y z := by
    rw [value,value]
    change (1/2:ℝ) * ω (K (U y.val)) (K (U z.val)) = _
    rw [← ku,← ku,keep]
  obtain ⟨T,tp,tu⟩ := solve g B v gd (fun x y => inv.fixed x.val y.val) binv
  have iso (y z : L) : ω y.val z.val = 0 :=
    LinearMap.BilinForm.mem_orthogonal_iff.mp (show z.val ∈ ω.orthogonal L by
      rw [lag];exact z.property) _ y.property
  have half (y z : L) : h (T y).val z.val = (1/2:ℝ) * ω (K y.val) (K z.val) :=
    (tp y z).trans (value y z)
  refine ⟨J + L.subtype.comp T,?_,?_,?_⟩
  · intro y z
    change ω (K y.val + (T y).val) (K z.val + (T z).val) = 0
    rw [map_add ω,LinearMap.add_apply,map_add,map_add,iso,skew (T y).val (K z.val),
      kp y.val (T z).val,kp z.val (T y).val,
      inv.symm y.val,inv.symm z.val,half,half,skew (K z.val)]
    ring
  · intro y ne
    change 0 < ω (K y.val + (T y).val) y.val
    rw [map_add,LinearMap.add_apply,kp,iso,add_zero]
    exact gp y ne
  intro y
  change U (K y.val + (T y).val) = K (U y.val) + (T (v y)).val
  rw [map_add,ku,← tu]
  rfl

end Frontier.RudolphHandles5Metric
end
