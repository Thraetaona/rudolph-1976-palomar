module

public import Frontier.RudolphTrace8G.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8H
open Complex Finset
open scoped Real ComplexConjugate
open Frontier.RudolphTrace8G


def bend (n k j : ℕ) :=
  saw n k + saw n (k*j) - saw n (k*(j+1))

def amplitude (n k j : ℕ) :=
  2 * Real.sin (π * slope n (k*j)) * Real.sin (π * (slope n k + slope n (k*j))) /
    Real.sin (π * slope n k)

abbrev Diagonal_Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ k j : ℕ, 
    let z := root n ^ k
    (1 - z^j) * conj (∑ r ∈ range (j+1), z^r) = -I * (amplitude n k j : ℂ)

abbrev Sense_Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ∀ k j : ℕ, 
    let b := bend n k j
    let c := amplitude n k j
    (b = 0 ∧ c = 0) ∨ (b = 1 ∧ 0 < c) ∨ (b = -1 ∧ c < 0)

end Frontier.RudolphTrace8H
end
