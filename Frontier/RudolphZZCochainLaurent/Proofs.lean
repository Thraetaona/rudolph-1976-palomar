module

public import Frontier.RudolphZZCochainLaurent.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCochainLaurent
open LaurentPolynomial

noncomputable section

theorem relation : Relation_Stmt := by
  intro k M _ _ _ _ h
  let ε := eval₂ (RingHom.id k) (1 : kˣ)
  have hd : ε (diff k) = 0 := by simp [ε,diff]
  have hs : (⊤ : Submodule (L k) M) ≤ RingHom.ker ε • (⊤ : Submodule (L k) M) := by
    intro x _
    obtain ⟨m,rfl⟩ := h x
    exact Submodule.smul_mem_smul (show diff k ∈ RingHom.ker ε from hd) (Submodule.mem_top (x := m))
  obtain ⟨a,ha,zero⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (RingHom.ker ε) _ Module.Finite.fg_top hs
  change ε (a-1) = 0 at ha
  rw [map_sub,map_one,sub_eq_zero] at ha
  exact ⟨a,fun he => by rw [he,map_zero] at ha; exact zero_ne_one ha,ha,fun m => zero m trivial⟩

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

private theorem evaluate (f : L k →ₐ[k] B) (p : Polynomial k) :
    Polynomial.aeval (f (T 1)) p = f (Polynomial.toLaurent p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C,Polynomial.toLaurent_C,C_eq_algebraMap,AlgHom.commutes]
  | add p q hp hq => rw [map_add,hp,hq,map_add,map_add]
  | monomial n a _ =>
    simp only [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
      Polynomial.toLaurent_C,Polynomial.toLaurent_X,C_eq_algebraMap,AlgHom.commutes]

private theorem algebraicGenerator (f : L k →ₐ[k] B) (a : L k) (ha : a ≠ 0)
    (h : f a = 0) : IsAlgebraic k (f (T 1)) := by
  obtain ⟨n,p,hp⟩ := exists_T_pow a
  refine ⟨p,fun h0 => ?_,?_⟩
  · rw [h0,map_zero] at hp
    exact ha ((isUnit_T (R := k) n).mul_left_inj.mp
      (show a * T n = 0 * T n by rw [zero_mul]; exact hp.symm))
  · rw [evaluate,hp,map_mul,h,zero_mul]

private theorem finiteAlgebra (f : L k →ₐ[k] B) (hf : Function.Surjective f)
    (a : L k) (ha : a ≠ 0) (h : f a = 0) : Module.Finite k B := by
  let S : Set B := {f (T 1), f (T (-1))}
  have h1 := algebraicGenerator f a ha h
  let : Invertible (f (T 1)) := Invertible.map f (T 1)
  have h2 : IsAlgebraic k (f (T (-1))) := by
    have hinv : ⅟(f (T 1)) = f (T (-1)) := invOf_eq_right_inv (by
      rw [← map_mul,← T_add,add_neg_cancel,T_zero,map_one])
    rw [← hinv]
    exact h1.invOf
  have fin : Module.Finite k (Algebra.adjoin k S) := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral ((Set.finite_singleton _).insert _)
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact h1.isIntegral
    · rw [Set.mem_singleton_iff.mp hx]
      exact h2.isIntegral
  have top : Algebra.adjoin k S = ⊤ := by
    let A := Algebra.adjoin k S
    apply top_unique
    intro x hx
    clear hx
    obtain ⟨r,rfl⟩ := hf x
    induction r using LaurentPolynomial.induction_on with
    | h_C u =>
      rw [C_eq_algebraMap,AlgHom.commutes]
      exact A.algebraMap_mem _
    | h_add hp hq => rw [map_add]; exact A.add_mem hp hq
    | h_C_mul_T n u h =>
      rw [T_add,← mul_assoc,map_mul]
      exact A.mul_mem h (Algebra.subset_adjoin (show f (T 1) ∈ S by simp [S]))
    | h_C_mul_T_Z n u h =>
      rw [T_sub,← mul_assoc,map_mul]
      exact A.mul_mem h (Algebra.subset_adjoin (show f (T (-1)) ∈ S by simp [S]))
  rw [top] at fin
  exact Module.Finite.equiv (Subalgebra.topEquiv (R := k) (A := B)).toLinearEquiv

theorem torsion : Torsion_Stmt := by
  intro k M _ _ _ _ _ _ h
  obtain ⟨a,ha,hz⟩ := h
  let I := Module.annihilator (L k) M
  have h0 : Ideal.Quotient.mkₐ k I a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Module.mem_annihilator.mpr hz)
  let : Module.Finite k (L k ⧸ I) :=
    finiteAlgebra (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I) a ha h0
  let hM := Module.isTorsionBySet_annihilator (L k) M
  let := hM.module
  let : IsScalarTower (L k) (L k ⧸ I) M := hM.isScalarTower
  let : IsScalarTower k (L k ⧸ I) M := hM.isScalarTower
  let : Module.Finite (L k ⧸ I) M := Module.Finite.of_restrictScalars_finite (L k) _ _
  exact Module.Finite.trans (L k ⧸ I) M

theorem cover : Cover_Stmt := by
  intro k X Y Z M _ _ _ _ _ _ _ _ _ _ _ _ p b hb pi hs hp hi h
  let : IsNoetherianRing (L k) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial k)) _ inferInstance
  let : Module.Finite (L k) M := Module.Finite.of_surjective pi hs
  have onto : Function.Surjective (fun m : M => diff k • m) := by
    intro m
    obtain ⟨y,rfl⟩ := hs m
    obtain ⟨x,z,he⟩ := h y y.property
    have hz : b z = 0 := by
      have hc : b y = 0 := y.property
      rw [he,map_add,hb,zero_add,map_smul] at hc
      exact hi (hc.trans (smul_zero (diff k)).symm)
    let v : LinearMap.ker b := ⟨z,hz⟩
    have hy : y = ⟨p x,hb x⟩ + diff k • v := Subtype.ext he
    refine ⟨pi v,?_⟩
    rw [hy,map_add,map_smul,hp,zero_add]
  obtain ⟨a,ha,_,hz⟩ := relation k M onto
  exact ⟨onto,torsion k M ⟨a,ha,hz⟩⟩

end
end Frontier.RudolphCochainLaurent
