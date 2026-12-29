module

public import Frontier.RudolphWeights.Statements
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.FieldTheory.Finiteness

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphWinding
open Frontier.RudolphTowers Frontier.RudolphTrace Frontier.RudolphWeights
open Module

variable {N : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def period (D : Forest N) (i : Fin N) := D.copies i * (D.p i * D.q i)

/-- The page input. The equations refer to adjacent stages, the cellular
dimension formula and the orders of individual, globally named roots. -/
structure Cable (D : Forest N) (ord : ℕ → ℕ) : Prop where
  top : ∀ i, D.copies (D.root i) = 1 ∧ D.root (D.root i) = D.root i
  level : ∀ i, 0 < D.copies i
  unique : ∀ i j, D.root i = D.root j → D.copies i = D.copies j → i = j
  size : ∀ i, 2 ≤ D.p i ∧ D.p i < D.q i
  step : ∀ j, (j = D.root j ∧ D.incoming j = (0,1)) ∨
    ∃ i, D.root i = D.root j ∧ D.copies j = D.copies i * D.p i ∧
      D.p i * (D.p j * D.q j) < D.q i ∧
      D.incoming j = (if D.positive (D.root j) then (D.p i : ℤ) else -(D.p i : ℤ), D.q i) ∧
      ∀ k, D.Below k j → k ≠ j → D.Below k i
  euler : ∀ i, (D.atoms i).card + D.copies i * (D.p i + D.q i) =
    D.copies i + period D i
  orders : ∀ i, (∃ a ∈ D.atoms i, ord a = period D i) ∧
    ∀ a ∈ D.atoms i, ord a ∣ period D i

/-- Over a finite splitting field the two projections are the block's
reciprocal eigenprojections. Conjugation is needed only as a bijection. -/
structure Slot (ω : LinearMap.BilinForm K V) (P : Submodule K V) (φ : V ≃ V)
    (e f : V →ₗ[K] V) : Prop where
  adjoint : ∀ x y, ω (e x) y = ω x (f y)
  projects : ∀ x, f (f x) = f x
  stable : ∀ x ∈ P, f x ∈ P
  preserves : ∀ x, φ x ∈ P ↔ x ∈ P
  swaps : ∀ x, φ (e x) = f (φ x)

def Spectrum (D : Forest N) (ω : LinearMap.BilinForm K V) (P : Submodule K V) (φ : V ≃ V) : Prop :=
  ∀ i a, a ∈ D.atoms i → ∃ e f, Slot ω P φ e f ∧
    finrank K (LinearMap.range f) = (D.fiber i a).card

abbrev Regular_Stmt : Prop :=
  ∀ {m : ℕ} (D : Forest m) (ord : ℕ → ℕ), Cable D ord → D.Regular

abbrev Rank_Stmt : Prop :=
  ∀ {k B : Type} [Field k] [Finite k] [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    (ω : LinearMap.BilinForm k B) (P : Submodule k B) (φ : B ≃ B) (e f : B →ₗ[k] B),
    ω.Nondegenerate → ω.orthogonal P = P → Slot ω P φ e f →
    finrank k (LinearMap.range f) = 2 * finrank k (P.map e)

abbrev Parity_Stmt : Prop :=
  ∀ {m : ℕ} {k B : Type} [Field k] [Finite k] [AddCommGroup B] [Module k B]
    [FiniteDimensional k B] (D : Forest m) (ω : LinearMap.BilinForm k B)
    (P : Submodule k B) (φ : B ≃ B),
    ω.Nondegenerate → ω.orthogonal P = P → Spectrum D ω P φ → D.Parity

/-- Conditional cancellation with separate fields for the base splitting,
the finite group labels, and the characteristic-zero trace. -/
abbrev Finish_Stmt : Prop :=
  ∀ {m : ℕ} {k B R W L : Type} [Field k] [Finite k] [AddCommGroup B] [Module k B]
    [FiniteDimensional k B] [Field R] [AddCommGroup W] [Module R W] [DecidableEq W]
    [Field L] [CharZero L] (D : Forest m) (ord : ℕ → ℕ) (ω : LinearMap.BilinForm k B)
    (P : Submodule k B) (φ : B ≃ B) (F : (Fin m → R) →ₗ[R] W) (S : Samples L),
    Cable D ord → ω.Nondegenerate → ω.orthogonal P = P → Spectrum D ω P φ →
    (1 : R) ≠ -1 → Multipliers D F → Valid D S → LabelTraces D F S →
    D.Paired ∧ ∀ t, coefficient D t = 0

end Frontier.RudolphWinding
