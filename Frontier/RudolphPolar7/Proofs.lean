module

public import Frontier.RudolphPolar7.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
noncomputable section
open Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module
open scoped RealInnerProductSpace Classical
namespace Frontier.RudolphPolar7
variable {H : Type} [AddCommGroup H] [Module ℝ H]

theorem invRoot : Sqrt_Stmt := by
  intro E _ _ _ B h p
  let n := finrank ℝ E
  let b := h.eigenvectorBasis (rfl : finrank ℝ E = n)
  let a := h.eigenvalues (rfl : finrank ℝ E = n)
  have eb (i : Fin n) : B (b i) = a i • b i := h.apply_eigenvectorBasis rfl i
  have pos (i : Fin n) : 0 < a i := by
    have r := p (b i) (b.orthonormal.ne_zero i)
    rw [eb,real_inner_smul_right,real_inner_self_eq_norm_sq,b.norm_eq_one] at r
    simpa using r
  let w := fun r : ℝ => (Real.sqrt r)⁻¹
  let P : End ℝ E := b.toBasis.constr ℝ fun i => w (a i) • b i
  have pb (i : Fin n) : P (b i) = w (a i) • b i :=
    b.toBasis.constr_basis ℝ _ i
  have ev (x : E) (u : ℝ) (e : B x = u • x) : P x = w u • x := by
    conv_lhs => rw [← b.sum_repr x]
    conv_rhs => rw [← b.sum_repr x]
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,pb,smul_comm (w u)]
    by_cases r : a i = u
    · rw [r]
    have z : ⟪b i,x⟫ = 0 := by
      have q := h (b i) x
      rw [eb,e,real_inner_smul_left,real_inner_smul_right] at q
      exact (mul_eq_zero.mp (show (a i-u)*⟪b i,x⟫ = 0 by rw [sub_mul,q,sub_self])).resolve_left (sub_ne_zero.mpr r)
    rw [b.repr_apply_apply,z,zero_smul,zero_smul]
  refine ⟨P,?_,?_,?_⟩
  · intro x
    conv_lhs => rw [← b.sum_repr x]
    conv_rhs => rw [← b.sum_repr x]
    rw [map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul,eb,pb]
    unfold w
    rw [smul_smul (Real.sqrt _)⁻¹,← sq,inv_pow,Real.sq_sqrt (pos i).le,smul_inv_smul₀ (pos i).ne']
  · intro x hx
    have ex : ∃ i, ⟪b i,x⟫ ≠ 0 := by
      by_contra! z
      apply hx
      simpa only [b.repr_apply_apply,z,zero_smul,Finset.sum_const_zero] using (b.sum_repr x).symm
    obtain ⟨i,hi⟩ := ex
    conv_rhs => rhs; rw [← b.sum_repr x]
    rw [map_sum,inner_sum]
    have val (j) : ⟪x,P (b.repr x j • b j)⟫ = w (a j) * ⟪b j,x⟫^2 := by
      rw [map_smul,pb,real_inner_smul_right,real_inner_smul_right,b.repr_apply_apply,real_inner_comm x]
      ring
    simp only [val]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (inv_pos.mpr (Real.sqrt_pos.mpr (pos j))).le (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (pos i))) (sq_pos_of_ne_zero hi)⟩
  intro L hL x
  rw [← b.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,pb,map_smul,map_smul]
  exact congrArg _ (ev _ (a i) (by rw [hL,eb,map_smul]))

theorem polar : Polar_Stmt := by
  intro H _ _ _ ω g U nd sk keep h
  have gd : g.Nondegenerate := by
    constructor
    · intro x hx
      by_contra ne
      exact (h.pos x ne).ne' (hx x)
    intro x hx
    by_contra ne
    exact (h.pos x ne).ne' (hx x)
  let A := (ω.toDual nd).trans (g.toDual gd).symm
  have form (x y) : g (A x) y = ω x y :=
    DFunLike.congr_fun ((g.toDual gd).apply_symm_apply (ω.toDual nd x)) y
  have Uinj : Function.Injective U := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply nd.1
    intro y
    rw [← keep,hx,map_zero,LinearMap.zero_apply]
  have UA (x) : A (U x) = U (A x) := by
    apply (g.toDual gd).injective
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := (LinearMap.injective_iff_surjective.mp Uinj) z
    change g (A (U x)) (U y) = g (U (A x)) (U y)
    rw [form,keep,h.fixed,form]
  have cross (x y) : g (A x) y = - g x (A y) := by rw [form,sk,h.symm x,form]
  let cd : InnerProductSpace.Core ℝ H := {
    inner := fun x y => g x y
    conj_inner_symm := fun x y => h.symm y x
    re_inner_nonneg := by
      intro x
      change 0 ≤ g x x
      by_cases e : x = 0
      · simp [e]
      exact (h.pos x e).le
    add_left := fun x y z => by simp
    smul_left := fun x y r => by simp
    definite := fun x he => Classical.byContradiction fun ne => (h.pos x ne).ne' he }
  let _ : NormedAddCommGroup H := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ H := InnerProductSpace.ofCore cd.toCore
  let B : End ℝ H := -(A.toLinearMap * A.toLinearMap)
  have eq (x) : B x = - A (A x) := rfl

  have sy : B.IsSymmetric := by
    intro x y
    change g (B x) y = g x (B y)
    rw [eq,eq,map_neg,LinearMap.neg_apply,map_neg,cross,cross x,neg_neg]
  have pos (x) (hx : x ≠ 0) : 0 < ⟪x,B x⟫ := by
    change 0 < g x (B x)
    rw [h.symm,eq,map_neg,LinearMap.neg_apply,cross,neg_neg]
    exact h.pos (A x) (fun h => hx (A.injective (h.trans A.map_zero.symm)))
  obtain ⟨P,sq,hp,com⟩ := invRoot B sy pos
  have cm (L : End ℝ H) (e : ∀ x, A (L x) = L (A x)) (x) : P (L x) = L (P x) :=
    com L (fun y => by rw [eq,eq,e,e,map_neg]) x
  have ap (x) : P (A x) = A (P x) := cm A.toLinearMap (fun _ => rfl) x
  let J : End ℝ H := P.comp A.toLinearMap
  have jj (x) : J (J x) = -x := by
    change P (A (P (A x))) = _
    have k := sq x
    rw [eq,map_neg,map_neg] at k
    rw [← ap]
    exact neg_eq_iff_eq_neg.mp k
  let e : H ≃ₗ[ℝ] H := { J with
    invFun := fun x => - J x
    left_inv := fun x => by change -J (J x) = x; rw [jj,neg_neg]
    right_inv := fun x => by change J (-J x) = x; rw [map_neg,jj,neg_neg] }
  refine ⟨e,⟨jj,?_,?_⟩,?_⟩
  · intro x ne
    rw [← form]
    exact hp (A x) (fun h => ne (A.injective (h.trans A.map_zero.symm)))
  · intro x
    change U (P (A x)) = P (A (U x))
    rw [UA,cm U UA]
  intro L so sg x
  have la (y) : A (L y) = L (A y) := by
    apply (g.toDual gd).injective
    apply LinearMap.ext
    intro z
    change g (A (L y)) z = g (L (A y)) z
    rw [form,so,sg,form]
  change P (A (L x)) = L (P (A x))
  rw [la,cm L la]

end Frontier.RudolphPolar7
end
