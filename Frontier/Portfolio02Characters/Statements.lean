module

public import Frontier.Portfolio02Boundary.Proofs
public import Canon.GroupTheory.Metabolizer
public import Canon.Lemmas.FurtherTheory.CassonGordonTau.LinkingCharacter

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.Portfolio02Characters

noncomputable section

open Frontier.Portfolio02Packets
open Finset Frontier.Review02Levine

open Frontier.Portfolio02Boundary
open FurtherTheory.CassonGordonTau

abbrev QZ := AddCircle (1:ℚ)
abbrev Modulus (V : Seifert) := 3 ^ multiplicity 3 V.det

variable {H : Type} [AddCommGroup H]

def full (l : H →+ H →+ QZ) : (Fin 4 → H) →+ (Fin 4 → H) →+ QZ :=
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => ∑ j, l (v j) (w j))
    (by intros; simp [sum_add_distrib])) (by intros; ext; simp [sum_add_distrib])

def Kills {s : ℕ} (L : AddSubgroup (Fin 4 → H)) (φ : Fin 4 → H →+ ZMod s) : Prop :=
  ∀ v ∈ L, ∑ j, φ j (v j) = 0

def Represents {s : ℕ} [NeZero s] (l : H →+ H →+ QZ) (χ : H →+ ZMod s) (x : H) : Prop :=
  ∀ y, fraction s (χ y) = l y x

/-- A family of finite characters on the full group. The direct-sum
    characters kill the full metabolizer, including all other primes. -/
def Repeated (l : H →+ H →+ QZ) (s : ℕ) [NeZero s] (L : AddSubgroup (Fin 4 → H)) : Prop :=
  ∃ (k : ℕ) (X Y : Type) (_ : Fintype X) (_ : Fintype Y),
    0 < k ∧ Nonempty X ∧ Nonempty Y ∧
    ∃ (x : Y → H) (χ : Y → H →+ ZMod s) (e : X × Fin 4 ≃ Fin (3^k) × Y),
      (∀ y, Represents l (χ y) (x y)) ∧
      (∀ i, Kills L (fun j => χ (e (i,j)).2)) ∧ (∑ y, l (x y) (x y)) ≠ 0

/-- Use the actual rational linking group, Canon metabolizer and Canon
    character convention. No primary decomposition is supplied. -/
abbrev FullGroup_Stmt : Prop :=
  ∀ (V : Seifert), V.Related Seifert.five →
  ∀ (H : Type) [AddCommGroup H] [Finite H], Nat.card H = V.det →
  ∀ (l : H →+ H →+ QZ), (∀ x y, l x y = l y x) → (∀ x, (∀ y, l x y = 0) → x = 0) →
  ∀ L, (full l).IsMetabolizer L → Repeated l (Modulus V) L

/-- Every possible rational lift forces a nonzero sum on a single
    prime-power character killing the whole subgroup. -/
abbrev Detect_Stmt : Prop :=
  ∀ (V : Seifert), V.Related Seifert.five →
  ∀ (H : Type) [AddCommGroup H] [Finite H], Nat.card H = V.det →
  ∀ (l : H →+ H →+ QZ), (∀ x y, l x y = l y x) → (∀ x, (∀ y, l x y = 0) → x = 0) →
  ∀ L, (full l).IsMetabolizer L →
    ∀ (c : ℤ), IsCoprime c 3 → ∀ (h : (H →+ ZMod (Modulus V)) → ℚ),
      (∀ χ x, Represents l χ x → (h χ : QZ) = c • l x x) →
      ∃ φ : Fin 4 → H →+ ZMod (Modulus V), Kills L φ ∧ ∑ j, h (φ j) ≠ 0

end

end Frontier.Portfolio02Characters

