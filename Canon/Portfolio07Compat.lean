module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Algebra.Category.ModuleCat.Colimits

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
open CategoryTheory Simplicial
open Convexity
namespace Canon

def oldSimplexHomeo {I : Type} [Fintype I] : StdSimplex ℝ I ≃ₜ stdSimplex ℝ I where
  toFun t := ⟨t.weights, t.weights_nonneg, t.total_of_fintype⟩
  invFun t := {
    weights := Finsupp.equivFunOnFinite.symm t.val
    nonneg i := by simpa using t.2.1 i
    total := by simpa [Finsupp.sum_fintype] using t.2.2 }
  left_inv t := by ext i; simp
  right_inv t := by ext i; simp
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    StdSimplex.continuous_weights_apply ℝ i) _
  continuous_invFun := by
    refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous_iff.mpr ?_
    simpa [Function.comp_def] using (continuous_subtype_val (p := (· ∈ stdSimplex ℝ I)))

theorem oldSimplexHomeo_map {I J : Type} [Fintype I] [Fintype J] (f : I → J)
    (x : StdSimplex ℝ I) :
    oldSimplexHomeo (x.map f) = stdSimplex.map f (oldSimplexHomeo x) := by
  classical
  refine DFunLike.coe_injective (funext fun j => ?_)
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  change (x.map f).weights j = ∑ i with f i = j, x.weights i
  rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply,
      ← Finset.sum_eq_of_subset (s₁ := { i | f i = j}) (by simp)
        _ (fun i _ hi ↦ Finsupp.single_eq_of_ne' (by simpa using hi))]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  obtain rfl : f i = j := by simpa using hi
  simp

end Canon
def TopCat.oldSSetEquiv (X : TopCat.{0}) (n : SimplexCategoryᵒᵖ) :
    ((TopCat.toSSet.obj X).obj n : Type) ≃ C(stdSimplex ℝ (Fin (n.unop.len + 1)), X) :=
  (X.toSSetObjEquiv n).trans {
    toFun f := f.comp ⟨Canon.oldSimplexHomeo.symm, Canon.oldSimplexHomeo.symm.continuous⟩
    invFun f := f.comp ⟨Canon.oldSimplexHomeo, Canon.oldSimplexHomeo.continuous⟩
    left_inv f := by ext t; simp
    right_inv f := by ext t; simp }

lemma Canon.delta_oldSimplex {X : Type} [TopologicalSpace X] {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n+2)), X)) (i : Fin (n+2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i
      (((TopCat.of X).oldSSetEquiv (Opposite.op ⦋n+1⦌)).symm σ) =
    ((TopCat.of X).oldSSetEquiv (Opposite.op ⦋n⦌)).symm
      (σ.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩) := by
  apply ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).injective
  ext x
  change σ (Canon.oldSimplexHomeo (StdSimplex.map i.succAbove x)) =
    σ (stdSimplex.map i.succAbove (Canon.oldSimplexHomeo x))
  rw [Canon.oldSimplexHomeo_map]
