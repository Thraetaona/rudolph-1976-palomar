module

public import Frontier.RudolphXPage.Statements
public import Frontier.RudolphXHodge.Statements
public import Frontier.RudolphXTurn.Statements
public import Frontier.RudolphCaps.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphYLine
open Frontier.RudolphTowers Frontier.RudolphTrace Frontier.RudolphCaps
  Frontier.RudolphWeights Frontier.RudolphWinding Frontier.RudolphReduction
  Frontier.RudolphXPage Frontier.RudolphXHodge Frontier.RudolphXTurn

noncomputable section
open scoped Classical

variable {n : ℕ} {k V : Type} [Field k] [AddCommGroup V] [Module k V]
  (D : Forest n) (F : (Fin n → k) →ₗ[k] V)

def onLine (i j : Fin n) : Prop := ∃ c : k, c ≠ 0 ∧ label D F j = c • label D F i

def least (i : Fin n) : Prop :=
  label D F i ≠ 0 ∧ ∀ j, onLine D F i j → D.copies i ≤ D.copies j

def returning (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => onLine D F i j ∧ D.copies j ∣ D.copies i

def displacement (i j : Fin n) (ℓ : ℕ) : ℝ :=
  if label D F j = label D F i then mid ℓ else 1-mid ℓ

variable {R A W : Type} [Field R] [AddCommGroup A] [Module R A]
  [AddCommGroup W] [Module R W]

/-- One returning boundary circle, with arbitrary affine displacement in
the first coordinate and arbitrary central displacement function. -/
structure Orbit (T : A →ₗ[R] A) (W : Type) [AddCommGroup W] (s : ℕ) where
  a : A
  f : A → W
  period : ∀ x, (centers T a f)^[s] x = x

def number {s : ℕ} {T : A →ₗ[R] A} (O : Orbit T W s) : ℝ :=
  Nat.card (Fixed (centers T O.a O.f))

def contributions (i : Fin n) (ℓ : ℕ) {s : ℕ} {T : A →ₗ[R] A}
    (O : (j : Fin n) → Fin (D.copies j) → Bool → Orbit T W s) : ℝ :=
  ∑ j ∈ returning D F i, ∑ c : Fin (D.copies j),
    (number (O j c true) *
      Real.cot (Real.pi * (displacement D F i j ℓ + turns (D.incoming j))) -
    number (O j c false) *
      Real.cot (Real.pi * (displacement D F i j ℓ + turns (D.outgoing j))))

/-- There is no equality between the real Hodge trace and the sum of the
local cotangents with the given affine actions. This is an obstruction
quantified over all such data. No vanishing or trace identity is assumed. -/
def discrepancy (i : Fin n) : Prop :=
  ∀ (ℓ : ℕ), 3 < ℓ →
  ∀ {R A W : Type} [Field R] [AddCommGroup A] [Module R A] [Finite A]
    [AddCommGroup W] [Module R W] [Finite W] (s : ℕ) (T : A →ₗ[R] A)
    (O : (j : Fin n) → Fin (D.copies j) → Bool → Orbit T W s), (s : R) ≠ 0 →
  ∀ {X B Y H : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup B] [Module ℝ B]
    [FiniteDimensional ℝ B] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (ω : LinearMap.BilinForm ℝ H) (J : H ≃ₗ[ℝ] H) (U : Module.End ℝ H),
    ω.Nondegenerate → Compatible ω J U → Cutting X B Y ω U →
    signed J U ≠ contributions D F i ℓ O

abbrev Pair_Stmt : Prop :=
  ∀ {m : ℕ} (D : Forest m) (ord : ℕ → ℕ), Cable D ord → D.Parity →
    (∀ i, ∃ j, D.rev j = D.cut i ∧ D.copies j = D.copies i ∧
      D.positive (D.root j) ≠ D.positive (D.root i)) → D.Paired

abbrev Detect_Stmt : Prop :=
  ∀ {m : ℕ} {K E Y : Type} [Field K] [Finite K] [AddCommGroup E] [Module K E]
    [AddCommGroup Y] [Module K Y] (D : Forest m) (ord : ℕ → ℕ)
    (ω : LinearMap.BilinForm K (Space D K)) (r : E →ₗ[K] Space D K)
    (pair : E →ₗ[K] Y →ₗ[K] K) (δ : Space D K →ₗ[K] Y)
    (ρ : ℕ → K) (rev : Equiv.Perm (Ix D)) (σ : K ≃+* K),
    (1:K) ≠ -1 → Cable D ord → DualSequence ω pair r δ → Page D ω r ρ rev σ →
    (D.Paired ∧ ∀ t, coefficient D t = 0) ∨
      ∃ i, least D (cups D ω r) i ∧ discrepancy D (cups D ω r) i

end
end Frontier.RudolphYLine
