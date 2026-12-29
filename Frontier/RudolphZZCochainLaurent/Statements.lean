module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCochainLaurent
open LaurentPolynomial

noncomputable section

abbrev L (k : Type) [Field k] := LaurentPolynomial k
def diff (k : Type) [Field k] : L k := T 1 - 1

/-- The relation can be normalized at the augmentation, uniformly over fields. -/
abbrev Relation_Stmt : Prop :=
  ∀ (k M : Type) [Field k] [AddCommGroup M] [Module (L k) M] [Module.Finite (L k) M],
    Function.Surjective (fun m : M => diff k • m) →
    ∃ a : L k, a ≠ 0 ∧ eval₂ (RingHom.id k) 1 a = 1 ∧ ∀ m : M, a • m = 0

abbrev Torsion_Stmt : Prop :=
  ∀ (k M : Type) [Field k] [AddCommGroup M] [Module k M] [Module (L k) M]
    [IsScalarTower k (L k) M] [Module.Finite (L k) M],
    (∃ a : L k, a ≠ 0 ∧ ∀ m : M, a • m = 0) → FiniteDimensional k M

/-- p and b are consecutive boundary operators. pi sends cycles to their
homology classes. It suffices that every lifted cycle bounds after setting
T to one, which covers the degree-one exception in the base circle argument.
No hypothesis that homology is finitely generated or torsion is required. -/
abbrev Cover_Stmt : Prop :=
  ∀ (k X Y Z M : Type) [Field k] [AddCommGroup X] [Module (L k) X]
    [AddCommGroup Y] [Module (L k) Y] [Module.Finite (L k) Y]
    [AddCommGroup Z] [Module (L k) Z] [AddCommGroup M] [Module k M]
    [Module (L k) M] [IsScalarTower k (L k) M]
    (p : X →ₗ[L k] Y) (b : Y →ₗ[L k] Z) (hb : ∀ x, b (p x) = 0)
    (pi : LinearMap.ker b →ₗ[L k] M),
    Function.Surjective pi → (∀ x, pi ⟨p x, hb x⟩ = 0) →
    Function.Injective (fun z : Z => diff k • z) →
    (∀ y, b y = 0 → ∃ x z, y = p x + diff k • z) →
    Function.Surjective (fun m : M => diff k • m) ∧ FiniteDimensional k M

end
end Frontier.RudolphCochainLaurent
