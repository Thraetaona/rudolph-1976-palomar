module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-!
A finite, conditional statement about nodes in a disjoint union of chains.
The construction of these data from a smooth disk is outside this module.
Angles are represented by signed reduced numerators and positive denominators
in the interval (-1/2, 1/2), with zero encoded as (0,1). For incoming angles
only distinctness from the outgoing angle is required. The spectral atoms
are arbitrary integer names for distinct complex roots, shared across nodes.
-/
namespace Frontier.RudolphTowers

abbrev Angle := ℤ × ℕ

def reflect (a : Angle) : Angle := (-a.1, a.2)

structure Forest (N : ℕ) where
  root : Fin N → Fin N
  copies : Fin N → ℕ
  p : Fin N → ℕ
  q : Fin N → ℕ
  positive : Fin N → Bool
  incoming : Fin N → Angle
  block : Fin N → ℕ
  atoms : Fin N → Finset ℕ

namespace Forest

variable {N : ℕ} (D : Forest N)

def outgoing (i : Fin N) : Angle :=
  (if D.positive (D.root i) then 1 else -1, D.p i * D.q i)

abbrev Below (i j : Fin N) : Prop :=
  D.root j = D.root i ∧ D.copies i ≤ D.copies j

/-- Ordered pairs split by the descendant set of i within a block. -/
def cut (i : Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun z =>
    D.block z.1 = D.block z.2 ∧ D.Below i z.1 ∧ ¬D.Below i z.2

def rev (i : Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun z =>
    D.block z.2 = D.block z.1 ∧ D.Below i z.2 ∧ ¬D.Below i z.1

structure Regular : Prop where
  root_one : ∀ i, D.copies (D.root i) = 1
  root_idem : ∀ i, D.root (D.root i) = D.root i
  level_pos : ∀ i, 0 < D.copies i
  unique : ∀ i j, D.root i = D.root j → D.copies i = D.copies j → i = j
  bounds : ∀ i, 2 ≤ D.p i ∧ D.p i < D.q i
  jump : ∀ i, D.incoming i ≠ D.outgoing i
  degree : ∀ i, (D.atoms i).card = D.copies i * ((D.p i - 1) * (D.q i - 1))
  exclusive : ∀ i, ∃ k ∈ D.atoms i, ∀ j, D.Below i j → k ∈ D.atoms j → j = i

def fiber (i : Fin N) (k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j => D.block j = D.block i ∧ k ∈ D.atoms j

/-- The even multiplicity condition (289) on the simple spectra. -/
def Parity : Prop :=
  ∀ i k, k ∈ D.atoms i → (D.fiber i k).card % 2 = 0

def forward (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => D.copies j = D.copies i ∧ D.cut j = D.cut i

def backward (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => D.copies j = D.copies i ∧ D.rev j = D.cut i

/-- The coefficient of the outgoing angle of i in (290) after combining the
two successive edges at a unary sum. Opposite cuts reflect angles and signs. -/
def Coefficient (i : Fin N) : Prop :=
  ((D.forward i).filter fun j => D.incoming j = D.outgoing i).card +
  ((D.backward i).filter fun j => reflect (D.outgoing j) = D.outgoing i).card =
  ((D.forward i).filter fun j => D.outgoing j = D.outgoing i).card +
  ((D.backward i).filter fun j => reflect (D.incoming j) = D.outgoing i).card

def Balance : Prop := ∀ i, (D.cut i).Nonempty → D.Coefficient i

/-- Pair every occurrence and make all pairings respect the *same* tower match. -/
def Paired : Prop :=
  ∃ mate : Fin N → Fin N, Function.Involutive mate ∧
    ∀ i, mate i ≠ i ∧ D.root (mate i) = mate (D.root i) ∧
      D.positive (D.root (mate i)) ≠ D.positive (D.root i) ∧
      D.copies (mate i) = D.copies i ∧
      D.p (mate i) = D.p i ∧ D.q (mate i) = D.q i ∧
      D.block (mate i) = D.block i ∧
      (∀ j, D.block j = D.block i → j = i ∨ j = mate i)

end Forest

abbrev TowerPairing_Stmt : Prop :=
  ∀ {N : ℕ} (D : Forest N), D.Regular → D.Parity → D.Balance → D.Paired

abbrev ProductAndDegree_Stmt : Prop :=
  ∀ a b c d : ℕ, 2 ≤ a → a < b → 2 ≤ c → c < d → a*b = c*d →
    (a-1)*(b-1) = (c-1)*(d-1) → a = c ∧ b = d

end Frontier.RudolphTowers
