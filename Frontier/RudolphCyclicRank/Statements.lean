module

public import Frontier.RudolphOrbitSpan.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphCyclicRank
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCochainEnds
  Frontier.RudolphCochainCover Frontier.RudolphFieldShift Frontier.RudolphOrbitSpan
open LaurentPolynomial
noncomputable section

abbrev H2 (k X : Type) [Field k] [TopologicalSpace X] :=
  Homology (rel2 k (∅ : Set X)) (rel3 k ∅)

def Small (k X Y : Type) [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y,X)) : Prop :=
  ∃ s : Set (Tri X), s.Finite ∧
    ∀ c : Chains k (Basis Y Δ2), rel2 k ∅ c = 0 →
      ∃ y, c - rel3 k ∅ y ∈ Submodule.span k (gen k ∅ '' {u : Tri Y | p.comp u ∈ s})

abbrev Cyclic_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X} (t : Path x x), Integral t →
    ∀ {deg : Travel x →+ ℤ}, deg (cls t) = 1 →
    ∀ {Z : FiberBundleCore X X ℤ} (h : Regular deg Z) (k : Type) [Field k],
      Small k X Z.TotalSpace ⟨Z.proj,Z.continuous_proj⟩ →
      Module.Finite k (H2 k Z.TotalSpace) ∧
      ∃ M : Module (LaurentPolynomial k) (H2 k Z.TotalSpace),
        let _ := M
        IsScalarTower k (LaurentPolynomial k) (H2 k Z.TotalSpace) ∧
        Module.Finite (LaurentPolynomial k) (H2 k Z.TotalSpace) ∧
        (∀ c : LinearMap.ker (rel2 k (∅ : Set Z.TotalSpace)),
          ∃ v : LinearMap.ker (rel2 k (∅ : Set Z.TotalSpace)), v.val = act k h c.val ∧
            T (R := k) 1 • (denom _ (rel3 k ∅)).mkQ c = (denom _ (rel3 k ∅)).mkQ v) ∧
        ∃ a : LaurentPolynomial k, a ≠ 0 ∧ eval₂ (RingHom.id k) 1 a = 1 ∧
          ∀ v : H2 k Z.TotalSpace, a • v = 0
end
end Frontier.RudolphCyclicRank
