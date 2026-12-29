module

public import Frontier.RudolphTrace.Statements
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Pi

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphWeights
open Frontier.RudolphTowers Frontier.RudolphTrace

variable {N : ℕ} {k V : Type} [Field k] [AddCommGroup V] [Module k V]

/-- The linear map evaluates a weighted sum of the pushed bivectors.
A block is an equivalence class under all diagonal scalar relations. -/
structure Multipliers (D : Forest N) (F : (Fin N → k) →ₗ[k] V) : Prop where
  unit : F 1 = 0
  mul : ∀ x y, F x = 0 → F y = 0 → F (x*y) = 0
  blocks : ∀ a b, D.block a = D.block b ↔ ∀ x, F x = 0 → x a = x b

def indicator (D : Forest N) (i : Fin N) : Fin N → k :=
  fun a => if D.Below i a then 1 else 0

def label (D : Forest N) (F : (Fin N → k) →ₗ[k] V) (i : Fin N) : V :=
  F (indicator D i)

abbrev Interpolate_Stmt : Prop :=
  ∀ {m : ℕ} {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (D : Forest m) (F : (Fin m → K) →ₗ[K] W), Multipliers D F →
    ∀ x, F x = 0 ↔ ∀ a b, D.block a = D.block b → x a = x b

abbrev Lines_Stmt : Prop :=
  ∀ {m : ℕ} {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    (D : Forest m) (F : (Fin m → K) →ₗ[K] W), (1 : K) ≠ -1 → Multipliers D F →
    ∀ i, (label D F i ≠ 0 ↔ (D.cut i).Nonempty) ∧
      (∀ j, (label D F j = label D F i ↔ D.cut j = D.cut i) ∧
            (label D F j = -label D F i ↔ D.rev j = D.cut i)) ∧
      (∀ j (c : K), label D F i ≠ 0 → c ≠ 0 → label D F j = c • label D F i →
        c = 1 ∨ c = -1)

def LabelTraces {L : Type} [Field L] [DecidableEq V] (D : Forest N)
    (F : (Fin N → k) →ₗ[k] V) (S : Samples L) : Prop :=
  ∀ i, label D F i ≠ 0 → ∀ r,
    (∑ j ∈ Finset.univ.filter (fun j =>
      D.copies j ∣ D.copies i ∧ label D F j = label D F i),
        termAt D S (D.copies i) r id j) =
    ∑ j ∈ Finset.univ.filter (fun j =>
      D.copies j ∣ D.copies i ∧ label D F j = -label D F i),
        termAt D S (D.copies i) r reflect j

abbrev LabelCancellation_Stmt : Prop :=
  ∀ {m : ℕ} {K W L : Type} [Field K] [AddCommGroup W] [Module K W] [DecidableEq W]
    [Field L] [CharZero L] (D : Forest m) (F : (Fin m → K) →ₗ[K] W) (S : Samples L),
    (1 : K) ≠ -1 → Multipliers D F → D.Regular → D.Parity → Valid D S → LabelTraces D F S →
    D.Paired ∧ ∀ t, coefficient D t = 0

end Frontier.RudolphWeights
