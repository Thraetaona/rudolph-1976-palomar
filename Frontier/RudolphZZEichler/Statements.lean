module

public import Frontier.RudolphZSurface.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphEichler
open Frontier.RudolphTowers Frontier.RudolphYLine Frontier.RudolphZSurface
  Frontier.RudolphXHodge Module

noncomputable section
open scoped Classical

/-- Inverse of the tangent rotation, in positive turns. -/
def inverseTurn (θ : ℝ) : ℂ :=
  ⟨Real.cos (2 * (Real.pi * θ)), -Real.sin (2 * (Real.pi * θ))⟩

/-- Data at one point of the quotient curve. The orbit length is d, the
ramification index is e. The local generator is H^d. For the j-th character,
ord is the valuation upstairs of an eigenfunction, and pole is the allowed
pole order downstairs for the differential multiplying that eigenfunction. -/
structure Place (n : ℕ) (ζ : ℂ) where
  d : ℕ
  e : ℕ
  size : d * e = n
  angle : ℝ
  primitive : IsPrimitiveRoot (inverseTurn angle) e
  ord : Fin n → ℤ
  pole : Fin n → ℤ
  residue : Fin n → Fin e
  division : ∀ j, (↑(residue j).val : ℤ) = (e : ℤ) * pole j - ord j
  action : ∀ j, (ζ ^ j.val) ^ d = inverseTurn angle ^ (residue j).val

/-- Numerical divisor data on one invariant component. Include every
branched orbit and all zeros and poles of the chosen eigenfunctions. -/
structure Curve where
  n : ℕ
  nontrivial : 1 < n
  ζ : ℂ
  generator : IsPrimitiveRoot ζ n
  genus : ℕ
  count : ℕ
  place : Fin count → Place n ζ
  mult : Fin n → ℕ
  principal : ∀ j, ∑ p, ((place p).d : ℤ) * (place p).ord j = 0
  rr : ∀ j, (mult j : ℤ) = (genus : ℤ) - 1 + (if j.val = 0 then 1 else 0) +
    ∑ p, (place p).pole j

abbrev FixedPlace (C : Curve) := {p : Fin C.count // (C.place p).d = 1}

abbrev Fourier_Stmt : Prop :=
  ∀ (n : ℕ) (x : ℂ), 1 < n → IsPrimitiveRoot x n →
    ∑ j : Fin n, ((j.val : ℂ) / n) * x ^ j.val = 1 / (x - 1)

abbrev Rotation_Stmt : Prop :=
  ∀ θ : ℝ, 2 * (1 / (inverseTurn θ - 1)).im = Real.cot (Real.pi * θ)

abbrev Character_Stmt : Prop :=
  ∀ C : Curve, ∑ j, (C.mult j : ℂ) * C.ζ ^ j.val =
    1 + ∑ p : FixedPlace C, 1 / (inverseTurn (C.place p.val).angle - 1)

variable {h : ℕ} (C : Fin h → Curve)
abbrev Pair := Σ i : Fin h, Σ j : Fin (C i).n, Fin ((C i).mult j)
abbrev BasisIndex (m : ℕ) := ((Pair C) × Bool) ⊕ Fin m
def eigen (a : Pair C) : ℂ := (C a.1).ζ ^ a.2.1.val

variable {H : Type} [AddCommGroup H] [Module ℝ H]
  (J : H ≃ₗ[ℝ] H) (U : Module.End ℝ H)

/-- Invariant components contribute pairs consisting of real and imaginary
parts of holomorphic eigenforms. Remaining vectors are carried to the span
of vectors supported on other components. -/
structure Action where
  m : ℕ
  b : Basis (BasisIndex C m) ℝ H
  star₁ : ∀ a, J (b (.inl (a,false))) = b (.inl (a,true))
  star₂ : ∀ a, J (b (.inl (a,true))) = -b (.inl (a,false))
  pull₁ : ∀ a, U (b (.inl (a,false))) =
    (eigen C a).re • b (.inl (a,false)) - (eigen C a).im • b (.inl (a,true))
  pull₂ : ∀ a, U (b (.inl (a,true))) =
    (eigen C a).im • b (.inl (a,false)) + (eigen C a).re • b (.inl (a,true))
  moved : ∀ i, ∃ t : Finset (Fin m), i ∉ t ∧ ∃ v : Fin m → ℝ,
    J (U (b (.inr i))) = ∑ j ∈ t, v j • b (.inr j)

abbrev Signed_Stmt : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {k : ℕ} (A : Fin k → Curve)
    (L : V ≃ₗ[ℝ] V) (u : Module.End ℝ V), Action A L u →
    signed L u = ∑ p : (Σ i, FixedPlace (A i)),
      Real.cot (Real.pi * ((A p.1).place p.2.val).angle)

variable {n : ℕ} {K E R B W : Type} [Field K] [AddCommGroup E] [Module K E]
  [Field R] [AddCommGroup B] [Module R B] [AddCommGroup W]
  [Finite B] [Finite W] {s ℓ r : ℕ} {T : B →ₗ[R] B}
  {D : Forest n} {F : (Fin n → K) →ₗ[K] E} {i : Fin n}
  (P : Points D F i ℓ s r T W)

abbrev Center := Σ j : ↥(returning D F i), Σ c : Fin (D.copies j.val),
  Σ b : Bool, CentersOf (P.actions j.val c b)

def turn (p : Center P) : ℝ :=
  P.angle p.1.val p.2.1 p.2.2.1 p.2.2.2

/-- Exact matching with the individual fixed centers at the specified node.
The same real action and star are used throughout. -/
def Geometry (P : Points D F i ℓ s r T W) (J : H ≃ₗ[ℝ] H) (U : Module.End ℝ H) : Prop :=
  ∃ (h : ℕ) (A : Fin h → Curve), Nonempty (Action A J U) ∧
  ∃ e : (Σ a, FixedPlace (A a)) ≃ Center P,
    ∀ p, ((A p.1).place p.2.val).angle = turn P (e p)

abbrev Formula_Stmt : Prop :=
  ∀ {n : ℕ} {K E R B W : Type} [Field K] [AddCommGroup E] [Module K E]
    [Field R] [AddCommGroup B] [Module R B] [AddCommGroup W]
    [Finite B] [Finite W] {s ℓ r : ℕ} {T : B →ₗ[R] B}
    {D : Forest n} {F : (Fin n → K) →ₗ[K] E} {i : Fin n}
    {V : Type} [AddCommGroup V] [Module ℝ V]
    (P : Points D F i ℓ s r T W) (L : V ≃ₗ[ℝ] V) (u : Module.End ℝ V),
    Geometry P L u → signed L u = total D F P

end
end Frontier.RudolphEichler
