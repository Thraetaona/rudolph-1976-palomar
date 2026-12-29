module

public import Frontier.RudolphZZEichler.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphEichlerDivisors
open Frontier.RudolphEichler

abbrev Vec (n : ℕ) := Fin n → ℂ

/-- Vectors in Vec dim represent meromorphic differentials with poles at
most as prescribed by the positive part. The jet map imposes the negative
part. Injectivity on the kernel comes from pullback and multiplication by
a nonzero eigenfunction. No rank or surjectivity of the jet map is required. -/
structure Jets (g m pos neg : ℕ) where
  dim : ℕ
  hol : Vec g →ₗ[ℂ] Vec dim
  parts : Vec dim →ₗ[ℂ] Vec pos
  residue : Vec pos →ₗ[ℂ] ℂ
  jet : Vec dim →ₗ[ℂ] Vec neg
  pull : LinearMap.ker jet →ₗ[ℂ] Vec m
  holInj : Function.Injective hol
  regular : LinearMap.range hol ≤ LinearMap.ker parts
  meromorphic : LinearMap.ker residue ≤ LinearMap.range parts
  pullInj : Function.Injective pull

abbrev Estimate_Stmt : Prop :=
  ∀ g m pos neg : ℕ, Jets g m pos neg →
    (g : ℤ) - 1 + pos - neg ≤ m

abbrev Residues_Stmt : Prop :=
  ∀ {n : ℕ} {ζ : ℂ}, 1 < n → IsPrimitiveRoot ζ n → ∀ p : Place n ζ,
    2 * ∑ j, ((p.residue j).val : ℤ) = (n : ℤ) * ((p.e : ℤ) - 1)

/-- The Euler characteristic is taken after removing the marked points.
All branch values and all zeros and poles of the eigenfunctions are marked.
The multiplicities refer to the action upstairs on holomorphic forms. -/
structure Atlas where
  n : ℕ
  nontrivial : 1 < n
  ζ : ℂ
  generator : IsPrimitiveRoot ζ n
  genus : ℕ
  count : ℕ
  place : Fin count → Place n ζ
  mult : Fin n → ℕ
  principal : ∀ j, ∑ p, ((place p).d : ℤ) * (place p).ord j = 0
  euler : ℤ
  base : euler + count = 2 - 2 * (genus : ℤ)
  cover : n * euler + ∑ p, ((place p).d : ℤ) = 2 - 2 * ∑ j, (mult j : ℤ)
  descend : ∀ j, j.val = 0 → ∃ f : Vec genus →ₗ[ℂ] Vec (mult j), Function.Injective f
  jets : ∀ j, j.val ≠ 0 → Nonempty (Jets genus (mult j)
    (∑ p, ((place p).pole j).toNat) (∑ p, (-((place p).pole j)).toNat))

abbrev Multiplicity_Stmt : Prop :=
  ∀ A : Atlas, ∀ j, (A.mult j : ℤ) = (A.genus : ℤ) - 1 +
    (if j.val = 0 then 1 else 0) + ∑ p, (A.place p).pole j

abbrev DivisorCharacter_Stmt : Prop :=
  ∀ A : Atlas, ∑ j, (A.mult j : ℂ) * A.ζ ^ j.val =
    1 + ∑ p : {p : Fin A.count // (A.place p).d = 1},
      1 / (inverseTurn (A.place p.val).angle - 1)

end Frontier.RudolphEichlerDivisors
