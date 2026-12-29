module

/- A positive finite relation on character labels, for every prospective
   metabolizer. No signature invariant is an input to the construction. -/
public import Frontier.Review02Levine.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.Portfolio02Packets

noncomputable section

open Finset Frontier.Review02Levine

structure Pairing where
  A : Type
  [grp : AddCommGroup A]
  [ft : Fintype A]
  [de : DecidableEq A]
  odd : Odd (Nat.card A)
  b : A → A → T
  symm : ∀ x y, b x y = b y x
  add : ∀ x y z, b (x+y) z = b x z + b y z
  nd : ∀ x, (∀ y, b x y = 0) → x = 0

attribute [instance] Pairing.grp Pairing.ft Pairing.de

variable (B : Pairing) {r : ℕ}

def SelfDual (L : AddSubgroup (Fin r → B.A)) : Prop :=
  ∀ x, x ∈ L ↔ ∀ y ∈ L, ∑ i, B.b (x i) (y i) = 0

def row (x : Fin r → B.A) : B.A → ℤ :=
  ∑ i, Pi.single (x i) (1 : ℤ)

/-- The total boundary multiplicity of each label across the chosen copies.
    Indices in L are labelled entire sums. -/
def tally (L : AddSubgroup (Fin r → B.A)) [Fintype L] :
    (L → ℤ) →ₗ[ℤ] (B.A → ℤ) where
  toFun w := ∑ x : L, w x • row B x.val
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    mul_smul]

def phase : (B.A → ℤ) →+ T where
  toFun z := ∑ a, (z a) • (B.b a a)
  map_zero' := by simp
  map_add' z z' := by simp only [Pi.add_apply,add_smul,sum_add_distrib]

/-- A nonempty collection of allowed labels on whole sums. Its boundary
    splits into p^k identical lists and one such list has nonzero phase.
    Weights count copies and no orientation reversal is needed. -/
def Packet (p : ℕ) (L : AddSubgroup (Fin r → B.A)) [Fintype L]
    (k : ℕ) (w : L → ℤ) (z : B.A → ℤ) : Prop :=
  0 < k ∧ (∀ x, 0 ≤ w x ∧ w x < (p : ℤ)^k) ∧
  (∀ a, 0 ≤ z a) ∧ tally B L w = ((p : ℤ)^k) • z ∧ phase B z ≠ 0

/-- An intermediate signed relation in the integral incidence lattice. -/
abbrev Saturation_Stmt : Prop :=
  ∀ B : Pairing, Nat.card B.A % 4 = 3 → ∀ r : ℕ, 0 < r →
  ∀ (L : AddSubgroup (Fin r → B.A)) [Fintype L], SelfDual B L →
    ∃ (z : B.A → ℤ) (m : ℕ), 0 < m ∧ (m : ℤ) • z ∈ (tally B L).range ∧ phase B z ≠ 0

abbrev PositivePacket_Stmt : Prop :=
  ∀ (B : Pairing) (p e : ℕ), p.Prime → p % 4 = 3 → e % 2 = 1 → Nat.card B.A = p^e →
  ∀ r : ℕ, 0 < r → ∀ (L : AddSubgroup (Fin r → B.A)) [Fintype L], SelfDual B L →
    ∃ k w z, Packet B p L k w z

def Lift (h : B.A → ℚ) : Prop := ∀ a, ((h a : ℝ) : T) = B.b a a

/-- One exponent, independent of the lift. Even vanishing modulo p^k
    on the chosen copies would lead to a contradiction. -/
abbrev FinitePrecision_Stmt : Prop :=
  ∀ (B : Pairing) (p r : ℕ) (L : AddSubgroup (Fin r → B.A)) [Fintype L]
    (k : ℕ) (w : L → ℤ) (z : B.A → ℤ), Packet B p L k w z → p.Prime →
    ∀ h, Lift B h → ∃ x : L, 0 < w x ∧
      ¬ ∃ n : ℤ, (∑ i, h (x.val i)) = (p : ℚ)^k * n

/-- All representatives of the stated order-four class, arbitrary primary
    linking pairing of the correct size, only four copies needed. -/
abbrev FourCopies_Stmt : Prop :=
  Seifert.five.Four ∧ ∀ V : Seifert, V.Related Seifert.five →
  ∀ B : Pairing, Nat.card B.A = 3 ^ multiplicity 3 V.det →
  ∀ (L : AddSubgroup (Fin 4 → B.A)) [Fintype L], SelfDual B L →
    ∃ k w z, Packet B 3 L k w z ∧
      ∀ h, Lift B h → ∃ x : L, 0 < w x ∧
        ¬ ∃ n : ℤ, (∑ i, h (x.val i)) = (3 : ℚ)^k * n

end

end Frontier.Portfolio02Packets

