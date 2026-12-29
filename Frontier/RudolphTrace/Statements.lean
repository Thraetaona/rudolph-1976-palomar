module

public import Frontier.RudolphTowers.Statements
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTrace
open Frontier.RudolphTowers

variable {N : ℕ} {K : Type} [Field K]

def cayley (x : K) : K := (1 + x) / (1 - x)

def jump (z x y : K) : K := cayley (z * x) - cayley (z * y)

/-- Neither division by zero nor a repeated evaluation counts as evidence. -/
def Good (s : Fin 3 → K) (x y : K) : Prop :=
  Function.Injective s ∧ ∀ r, s r ≠ 0 ∧ 1 - s r * x ≠ 0 ∧ 1 - s r * y ≠ 0

abbrev ThreeSamples_Stmt : Prop :=
  ∀ {L : Type} [Field L] [CharZero L] (s : Fin 3 → L) (x y u v : L),
    Good s x y → Good s u v → x ≠ y →
    (∀ r, jump (s r) x y = jump (s r) u v) → x = u ∧ y = v

/-- The phase is evaluated only at actual endpoints and their reflections.
The geometric instance uses exp(2πia) and shifts exp(2πinξ/ℓ), ξ = 1,2,3. -/
structure Samples (K : Type) where
  phase : Angle → K
  shift : ℕ → Fin 3 → K

def endpoint (D : Forest N) (a : Angle) : Prop :=
  ∃ i, a = D.incoming i ∨ a = D.outgoing i ∨
    a = reflect (D.incoming i) ∨ a = reflect (D.outgoing i)

structure Valid (D : Forest N) (S : Samples K) : Prop where
  faithful : ∀ a b, endpoint D a → endpoint D b → S.phase a = S.phase b → a = b
  good : ∀ i, Good (S.shift (D.copies i)) (S.phase (D.incoming i)) (S.phase (D.outgoing i))
  goodRev : ∀ i, Good (S.shift (D.copies i))
    (S.phase (reflect (D.incoming i))) (S.phase (reflect (D.outgoing i)))

def along (D : Forest N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => D.copies j ∣ D.copies i ∧ D.cut j = D.cut i

def against (D : Forest N) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => D.copies j ∣ D.copies i ∧ D.rev j = D.cut i

def termAt (D : Forest N) (S : Samples K) (d : ℕ) (r : Fin 3)
    (f : Angle → Angle) (j : Fin N) : K :=
  (D.copies j : K) * jump (S.shift (D.copies j) r)
    (S.phase (f (D.incoming j)) ^ (d / D.copies j))
    (S.phase (f (D.outgoing j)) ^ (d / D.copies j))

/-- Three instances of (291) per represented direction at d = n_i.
Both sums still include all proper divisors of d. -/
def TraceEqualities (D : Forest N) (S : Samples K) : Prop :=
  ∀ i, (D.cut i).Nonempty → ∀ r,
    ∑ j ∈ along D i, termAt D S (D.copies i) r id j =
    ∑ j ∈ against D i, termAt D S (D.copies i) r reflect j

/-- The full formal point identity for arbitrary angle names. -/
def PointIdentity (D : Forest N) : Prop :=
  ∀ i, (D.cut i).Nonempty → ∀ a,
    ((D.forward i).filter fun j => D.incoming j = a).card +
    ((D.backward i).filter fun j => reflect (D.outgoing j) = a).card =
    ((D.forward i).filter fun j => D.outgoing j = a).card +
    ((D.backward i).filter fun j => reflect (D.incoming j) = a).card

abbrev Profile := Finset (ℕ × ℕ × ℕ)

/-- One triple of copy count, winding and slope magnitude per stage. -/
def profile (D : Forest N) (r : Fin N) : Profile :=
  (Finset.univ.filter fun i => D.root i = r).image fun i => (D.copies i, D.p i, D.q i)

/-- Each occurrence contributes exactly once, at its root. -/
def coefficient (D : Forest N) (t : Profile) : ℤ :=
  ∑ i, if D.root i = i ∧ profile D i = t then (if D.positive i then 1 else -1) else 0

abbrev Extract_Stmt : Prop :=
  ∀ {m : ℕ} {L : Type} [Field L] [CharZero L] (D : Forest m) (S : Samples L),
    D.Regular → D.Parity → Valid D S → TraceEqualities D S → PointIdentity D ∧ D.Balance

abbrev Cancel_Stmt : Prop :=
  ∀ {m : ℕ} (D : Forest m), D.Paired → ∀ t, coefficient D t = 0

abbrev TraceCancellation_Stmt : Prop :=
  ∀ {m : ℕ} {L : Type} [Field L] [CharZero L] (D : Forest m) (S : Samples L),
    D.Regular → D.Parity → Valid D S → TraceEqualities D S →
    D.Paired ∧ ∀ t, coefficient D t = 0

end Frontier.RudolphTrace
