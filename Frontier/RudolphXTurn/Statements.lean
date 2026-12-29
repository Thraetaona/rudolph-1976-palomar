module

public import Frontier.RudolphWinding.Statements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphXTurn
open Frontier.RudolphTowers Frontier.RudolphWinding

noncomputable section

def turns (a : Angle) : ℝ := (a.1 : ℝ) / (a.2 : ℝ)

def mid (ℓ : ℕ) : ℝ := ((ℓ:ℝ)-1)/(2*ℓ)

def localValue {n : ℕ} (D : Forest n) (i : Fin n) (t : ℝ) : ℝ :=
  Real.cot (Real.pi * (t + turns (D.incoming i))) -
    Real.cot (Real.pi * (t + turns (D.outgoing i)))

abbrev Prime_Stmt : Prop :=
  ∀ S : ℕ, S ≠ 0 → ∃ ℓ : ℕ, 3 < ℓ ∧ ℓ.Prime ∧ (ℓ : ZMod S) = -1

/-- The time exponent is ℓ^(2r+1), the degree over a seam is only ℓ.
Angles a and b live in an additive group, in particular ℝ/ℤ. -/
abbrev Rotation_Stmt : Prop :=
  ∀ {V : Type} [AddCommGroup V] (ℓ S s r : ℕ) (a b : V),
    (ℓ : ZMod S) = -1 → S ∣ s → ℓ.Coprime s → S • a = 0 → s • b = 0 →
    ℓ • b = (ℓ^(2*r+1)) • a → b = a

abbrev Gap_Stmt : Prop :=
  ∀ {n : ℕ} (D : Forest n) (ord : ℕ → ℕ), Cable D ord → ∀ i,
    let a := turns (D.incoming i)
    let b := turns (D.outgoing i)
    if D.positive (D.root i) then 0 ≤ a ∧ a < b ∧ b ≤ 1/6
    else -1/6 ≤ b ∧ b < a ∧ a ≤ 0

abbrev Local_Stmt : Prop :=
  ∀ {n : ℕ} (D : Forest n) (ord : ℕ → ℕ), Cable D ord → ∀ (i : Fin n) (ℓ : ℕ),
    3 < ℓ → ∀ t, t = mid ℓ ∨ t = 1 - mid ℓ →
    let a := t + turns (D.incoming i)
    let b := t + turns (D.outgoing i)
    (0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1) ∧
    if D.positive (D.root i) then 0 < localValue D i t else localValue D i t < 0

end
end Frontier.RudolphXTurn
