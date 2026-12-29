module

public import Frontier.RudolphTrace8H.Proofs
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8I
open Complex Finset Module
open scoped Real ComplexConjugate
open Frontier.RudolphTrace8G Frontier.RudolphTrace8H
variable {E : Type} [AddCommGroup E] [Module ℝ E] {A : E ≃ₗ[ℝ] E}
  {b : LinearMap.BilinForm ℝ E} {n : ℕ}


structure Cyclic (b : LinearMap.BilinForm ℝ E) (A : E ≃ₗ[ℝ] E) (n : ℕ) : Prop where
  pos : 0 < n
  period : A ^ n = 1
  iso : ∀ x y, b (A x) (A y) = b x y
  metric : ∀ x, 0 ≤ b x x

def entry (b : LinearMap.BilinForm ℝ E) (A : E ≃ₗ[ℝ] E) (n k : ℕ) (x y : E) :=
  ∑ r ∈ range n, conj ((root n ^ k)^r) * ↑(b ((A^r) x) y)

abbrev Resolution_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (b : LinearMap.BilinForm ℝ E) (A : E ≃ₗ[ℝ] E)
    {n : ℕ}, 0 < n → ∀ x y, (∑ k ∈ range n, (entry b A n k x y).re) = n * b x y

abbrev Intertwine_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {b : LinearMap.BilinForm ℝ E} {A : E ≃ₗ[ℝ] E}
    {n : ℕ}, Cyclic b A n → ∀ (k r : ℕ) x y,
    entry b A n k ((A^r) x) y = (root n ^ k)^r * entry b A n k x y ∧
    entry b A n k x ((A^r) y) = conj ((root n ^ k)^r) * entry b A n k x y

abbrev Positive_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {b : LinearMap.BilinForm ℝ E} {A : E ≃ₗ[ℝ] E}
    {n : ℕ}, Cyclic b A n → ∀ k x, 0 ≤ (entry b A n k x x).re

end Frontier.RudolphTrace8I
end
