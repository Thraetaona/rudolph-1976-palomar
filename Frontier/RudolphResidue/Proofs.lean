module

public import Frontier.RudolphResidue.Statements
public import Mathlib.Algebra.EuclideanDomain.Int

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open LaurentPolynomial Set
noncomputable section
namespace Frontier.RudolphResidue


variable {D : Type} [AddGroup D]

private lemma shifted (z i : ℤ) (P : LaurentPolynomial ℝ) :
    (T z * P).coeff i = P.coeff (-z+i) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]

/-- A finitely generated integral lattice contains every coefficient. -/
private lemma lattice (R : ℤ → D →+ D) (S : Set D)
    (gen : AddSubgroup.closure {x | ∃ s ∈ S, ∃ z : ℤ, x = R z s} = ⊤)
    (f : D →+ LaurentPolynomial ℝ) (eq : ∀ z x, f (R z x) = T z * f x) :
    ∀ x i, (f x).coeff i ∈ Submodule.span ℤ (⋃ s ∈ S, range (f s).coeff) := by
  let A := Submodule.span ℤ (⋃ s ∈ S, range (f s).coeff)
  intro x
  have hx : x ∈ AddSubgroup.closure {w | ∃ s ∈ S, ∃ z : ℤ, w = R z s} := by simp [gen]
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨s,hs,z,rfl⟩ := hx
    intro i
    rw [eq,shifted]
    exact Submodule.subset_span (mem_biUnion hs ⟨_,rfl⟩)
  | zero =>
    intro i
    rw [map_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    exact A.zero_mem
  | add x y _ _ hx hy =>
    intro i
    rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    exact A.add_mem (hx i) (hy i)
  | neg x _ hx =>
    intro i
    rw [map_neg,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply]
    exact A.neg_mem (hx i)

/-- Two equal coefficient characters force a nonzero value at the largest
surviving index to repeat beyond it. The shifts need not compose. -/
private lemma kills (p : ℕ) [Finite (D →+ ZMod p)] (R : ℤ → D →+ D)
    (f : D →+ LaurentPolynomial ℝ) (eq : ∀ z x, f (R z x) = T z * f x)
    (A : Submodule ℤ ℝ) (mem : ∀ x i, (f x).coeff i ∈ A)
    (χ : A →+ ZMod p) (x : D) (k : ℤ) : χ ⟨(f x).coeff k,mem x k⟩ = 0 := by
  classical
  let c : ℤ → D →+ A := fun i => AddMonoidHom.mk'
    (fun w => ⟨(f w).coeff i,mem w i⟩) (by
      intro a b
      apply Subtype.ext
      simp [map_add,AddMonoidAlgebra.coeff_add])
  let C : ℤ → D →+ ZMod p := fun i => χ.comp (c i)
  have move (i z : ℤ) : C i (R z x) = C (-z+i) x := by
    apply congrArg χ
    apply Subtype.ext
    exact (congrArg (fun P : LaurentPolynomial ℝ => P.coeff i) (eq z x)).trans
      (shifted z i (f x))
  have dup : ∃ i j : ℤ, i < j ∧ C i = C j := by
    obtain ⟨i,j,ne,he⟩ := Finite.exists_ne_map_eq_of_infinite C
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨i,j,lt,he⟩ := dup
  have supported (a : ℤ) (h : C a x ≠ 0) : a ∈ (f x).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    intro e
    have e' : c a x = 0 := Subtype.ext e
    exact h (by change χ (c a x) = 0; rw [e',map_zero])
  let U := (f x).coeff.support.filter (fun a => C a x ≠ 0)
  change C k x = 0
  by_contra hk
  have hu : U.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨supported k hk,hk⟩⟩
  let a := U.max' hu
  have ha : C a x ≠ 0 := (Finset.mem_filter.mp (U.max'_mem hu)).2
  have h1 := move i (i-a)
  rw [he,move,show -(i-a)+i = a by omega] at h1
  have hb : C (-(i-a)+j) x ≠ 0 := h1.trans_ne ha
  have le : -(i-a)+j ≤ a :=
    Finset.le_max' U _ (Finset.mem_filter.mpr ⟨supported _ hb,hb⟩)
  omega

private lemma annihilate (p : ℕ) [Finite (D →+ ZMod p)] (R : ℤ → D →+ D)
    (f : D →+ LaurentPolynomial ℝ) (eq : ∀ z x, f (R z x) = T z * f x)
    (S : Set D) (gen : AddSubgroup.closure {x | ∃ s ∈ S, ∃ z : ℤ, x = R z s} = ⊤) :
    let A := Submodule.span ℤ (⋃ s ∈ S, range (f s).coeff)
    ∀ χ : A →+ ZMod p, ∀ a : A, χ a = 0 := by
  let A := Submodule.span ℤ (⋃ s ∈ S, range (f s).coeff)
  intro A' χ a
  have h : A ≤ (LinearMap.ker χ.toIntLinearMap).map A.subtype := by
    apply Submodule.span_le.mpr
    intro r hr
    obtain ⟨s,hs,i,rfl⟩ := mem_iUnion₂.mp hr
    exact Submodule.mem_map.mpr ⟨_, LinearMap.mem_ker.mpr
      (kills p R f eq A (lattice R S gen f eq) χ s i), rfl⟩
  obtain ⟨b,hb,e⟩ := Submodule.mem_map.mp (h a.property)
  have eq' : b = a := Subtype.ext e
  rw [← eq']
  exact LinearMap.mem_ker.mp hb

theorem vanish : Vanish_Stmt := by
  intro D _ p _ _ R S hs gen f eq
  let A := Submodule.span ℤ (⋃ s ∈ S, range (f s).coeff)
  let finiteA : Module.Finite ℤ A := Module.Finite.span_of_finite ℤ
    (hs.biUnion fun s _ => (f s).coeff.finite_range)
  let b := Module.Free.chooseBasis ℤ A
  have empty (i : Module.Free.ChooseBasisIndex ℤ A) : False := by
    let χ : A →+ ZMod p := (Int.castRingHom (ZMod p)).toAddMonoidHom.comp
      (b.coord i).toAddMonoidHom
    have h := annihilate p R f eq S gen χ (b i)
    change ((b.coord i (b i) : ℤ) : ZMod p) = 0 at h
    simp [Module.Basis.coord_apply] at h
  apply AddMonoidHom.ext
  intro x
  apply LaurentPolynomial.ext
  intro i
  let a : A := ⟨(f x).coeff i,lattice R S gen f eq x i⟩
  have ha : a = 0 := by
    apply b.repr.injective
    exact Finsupp.ext fun i => False.elim (empty i)
  exact congrArg Subtype.val ha

end Frontier.RudolphResidue
end
