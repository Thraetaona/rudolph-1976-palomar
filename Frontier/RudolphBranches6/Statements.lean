module

public import Frontier.RudolphJets6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphBranches6
open Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Module Finset
open scoped Classical

/-- Orbit and tangent data for the first return on a single component. -/
structure Branch (n : ℕ) where
  d : ℕ
  e : ℕ
  size : d * e = n
  angle : ℝ
  primitive : IsPrimitiveRoot (inverseTurn angle) e

theorem existsStep {n : ℕ} (h : 1 < n) (ζ : ℂ) (hz : IsPrimitiveRoot ζ n) (b : Branch n) :
    ∃ k : Fin b.e, inverseTurn b.angle ^ k.val = ζ ^ b.d := by
  have : NeZero b.e := ⟨fun he => by have := b.size; rw [he,mul_zero] at this; omega⟩
  obtain ⟨k,hk,eq⟩ := b.primitive.eq_pow_of_pow_eq_one
    (show (ζ ^ b.d) ^ b.e = 1 by rw [← pow_mul,b.size,hz.pow_eq_one])
  exact ⟨⟨k,hk⟩,eq⟩

/-- Include two distinct marked orbits, allowing ordinary ones. The
relation is the single product of the local inverse monodromies. -/
structure Data where
  n : ℕ
  nontrivial : 1 < n
  ζ : ℂ
  generator : IsPrimitiveRoot ζ n
  g : ℕ
  count : ℕ
  two : 2 ≤ count
  b : Fin count → Branch n
  relation : n ∣ ∑ i, (b i).d * (existsStep nontrivial ζ generator (b i)).choose.val
  connected : g = 0 → ∀ j : Fin n, j.val ≠ 0 → ∃ i, ¬ n ∣ (b i).d * j.val

namespace Data
variable (D : Data)
def step (i : Fin D.count) := (existsStep D.nontrivial D.ζ D.generator (D.b i)).choose
def res (i : Fin D.count) (j : Fin D.n) := (D.step i).val * j.val % (D.b i).e
def weight (j : Fin D.n) := ∑ i, (D.b i).d * D.res i j
def degree (j : Fin D.n) := D.weight j / D.n
def mult (j : Fin D.n) := if j.val = 0 then D.g else D.g + D.degree j - 1
def pole (i : Fin D.count) (j : Fin D.n) : ℤ :=
  (if i.val = 0 then (D.degree j : ℤ) + 1 else 0) - (if i.val = 1 then 1 else 0)
def ord (i : Fin D.count) (j : Fin D.n) : ℤ :=
  ((D.b i).e : ℤ) * D.pole i j - D.res i j
end Data

abbrev Residue_Stmt : Prop :=
  ∀ D : Data, ∀ j, D.n * D.degree j = D.weight j ∧
    (∀ i, D.res i j < (D.b i).e ∧ (D.ζ ^ j.val) ^ (D.b i).d =
      inverseTurn (D.b i).angle ^ D.res i j) ∧
    (D.mult j : ℤ) = D.g - (1 : ℤ) + (if j.val = 0 then 1 else 0) + D.degree j

abbrev Principal_Stmt : Prop :=
  ∀ D : Data, ∀ j, (∑ i, ((D.b i).d : ℤ) * D.ord i j) = 0 ∧
    0 < ∑ i, (D.pole i j).toNat ∧ (∑ i, D.pole i j) = (D.degree j : ℤ)

end Frontier.RudolphBranches6
end
