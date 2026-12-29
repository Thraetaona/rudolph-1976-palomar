module

public import Frontier.RudolphTrace8I.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8J
open Complex Finset Module
open scoped Real ComplexConjugate
open Frontier.RudolphTrace8G Frontier.RudolphTrace8H
variable {E : Type} [AddCommGroup E] [Module ℝ E] {A : E ≃ₗ[ℝ] E}
  {b : LinearMap.BilinForm ℝ E} {n : ℕ}
open Frontier.RudolphTrace8I


def fourierOp (A : E ≃ₗ[ℝ] E) (n : ℕ) : End ℝ E :=
  (n:ℝ)⁻¹ • ∑ r ∈ range n, kernel n r • ((1 : End ℝ E) - (A^r).toLinearMap)

def jump (A : E ≃ₗ[ℝ] E) (n j : ℕ) : End ℝ E :=
  fourierOp A n + fourierOp (A^j) n - fourierOp (A^(j+1)) n

def segment (b : LinearMap.BilinForm ℝ E) (A : E ≃ₗ[ℝ] E) (j : ℕ) : LinearMap.BilinForm ℝ E :=
  b.comp ((1 : End ℝ E) - (A^j).toLinearMap) (∑ r ∈ range (j+1), (A^r).toLinearMap)

abbrev Scalar_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {b : LinearMap.BilinForm ℝ E} {A : E ≃ₗ[ℝ] E}
    {n : ℕ}, Cyclic b A n → ∀ (j k : ℕ) (x y : E),
    entry b A n k (jump A n j x) y = -I * ↑(bend n k j) * entry b A n k x y ∧
    entry b A n k x (jump A n j y) = I * ↑(bend n k j) * entry b A n k x y ∧
    entry b A n k (x - (A^j) x) (∑ r ∈ range (j+1), (A^r) y) =
      -I * ↑(amplitude n k j) * entry b A n k x y

abbrev Compression_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {b : LinearMap.BilinForm ℝ E} {A : E ≃ₗ[ℝ] E}
    {n : ℕ}, Cyclic b A n → (∀ x, b x x = 0 → x = 0) → ∀ j : ℕ,
    let J := jump A n j
    let ω := segment b A j
    (∀ x y, ω x (J (J y)) = -ω x y) ∧
    (∀ x, (J x = 0 ∧ ∀ y, ω y x = 0) ∨ 0 < ω x (J x))

end Frontier.RudolphTrace8J
end
