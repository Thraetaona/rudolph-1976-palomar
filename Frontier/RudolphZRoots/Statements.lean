module

public import Frontier.RudolphYLine.Statements
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZRoots
open Frontier.RudolphTowers Frontier.RudolphTrace Frontier.RudolphWinding
  Frontier.RudolphReduction Frontier.RudolphXPage Frontier.RudolphYLine

def multiples (N p : ℕ) := (Finset.range N).filter (p ∣ ·)

/-- Exponents in a single primitive S-th root. Remove the characters
factoring through either short orbit before taking all n-th roots. -/
def exps (S n p q : ℕ) : Finset ℕ :=
  let N := n * (p*q)
  ((Finset.range N) \ (multiples N p ∪ multiples N q)).image (S / N * ·)

variable {n : ℕ}

structure Numeric (D : Forest n) (S : ℕ) : Prop where
  top : ∀ i, D.copies (D.root i) = 1 ∧ D.root (D.root i) = D.root i
  level : ∀ i, 0 < D.copies i
  unique : ∀ i j, D.root i = D.root j → D.copies i = D.copies j → i = j
  size : ∀ i, 2 ≤ D.p i ∧ D.p i < D.q i
  step : ∀ j, (j = D.root j ∧ D.incoming j = (0,1)) ∨
    ∃ i, D.root i = D.root j ∧ D.copies j = D.copies i * D.p i ∧
      D.p i * (D.p j * D.q j) < D.q i ∧
      D.incoming j = (if D.positive (D.root j) then (D.p i : ℤ) else -(D.p i : ℤ), D.q i) ∧
      ∀ k, D.Below k j → k ≠ j → D.Below k i
  coprime : ∀ i, (D.p i).Coprime (D.q i)
  divides : ∀ i, period D i ∣ S
  indices : ∀ i, D.atoms i = exps S (D.copies i) (D.p i) (D.q i)

abbrev Selection_Stmt : Prop :=
  ∀ S : ℕ, S ≠ 0 → ∃ ℓ : ℕ, ∃ _ : Fact ℓ.Prime, 3 < ℓ ∧ (ℓ : ZMod S) = -1 ∧
    (1 : GaloisField ℓ 2) ≠ -1 ∧ ∃ ζ : GaloisField ℓ 2, orderOf ζ = S

abbrev Roots_Stmt : Prop :=
  ∀ {m : ℕ} (D : Forest m) (S : ℕ), S ≠ 0 → Numeric D S →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : ZMod S) = -1 →
    ∀ ζ : GaloisField ℓ 2, orderOf ζ = S →
    Cable D (fun a => orderOf (ζ ^ a)) ∧
    (∀ a b : Ix D, ζ ^ a.2.val = ζ ^ b.2.val → a.2.val = b.2.val) ∧
    ∃ rev : Equiv.Perm (Ix D), (∀ a, (rev a).1 = a.1) ∧
      (∀ a, ζ ^ a.2.val * ζ ^ (rev a).2.val = 1) ∧
      (∀ a, frobeniusEquiv (GaloisField ℓ 2) ℓ (ζ ^ a.2.val) = ζ ^ (rev a).2.val)

/-- No parity, Euler, order bound, spectral projections, roots, multiplier
equations, compatible affine action or system of trace equations is input. -/
abbrev Obstruction_Stmt : Prop :=
  ∀ S : ℕ, S ≠ 0 →
  ∃ ℓ : ℕ, ∃ _ : Fact ℓ.Prime, 3 < ℓ ∧ (ℓ : ZMod S) = -1 ∧
  ∃ ζ : GaloisField ℓ 2, orderOf ζ = S ∧
  ∀ {m : ℕ} (D : Forest m), Numeric D S →
  ∃ rev : Equiv.Perm (Ix D), (∀ a, (rev a).1 = a.1) ∧
    (∀ a, ζ ^ a.2.val * ζ ^ (rev a).2.val = 1) ∧
    (∀ a, frobeniusEquiv (GaloisField ℓ 2) ℓ (ζ ^ a.2.val) = ζ ^ (rev a).2.val) ∧
  let K := GaloisField ℓ 2
  ∀ {E Y : Type} [AddCommGroup E] [Module K E] [AddCommGroup Y] [Module K Y]
    (ω : LinearMap.BilinForm K (Space D K)) (r : E →ₗ[K] Space D K)
    (pair : E →ₗ[K] Y →ₗ[K] K) (δ : Space D K →ₗ[K] Y),
    DualSequence ω pair r δ → ω.Nondegenerate →
    (∀ v, rev.arrowCongr (frobeniusEquiv K ℓ).toEquiv v ∈ LinearMap.range r ↔
      v ∈ LinearMap.range r) →
    (∀ v ∈ LinearMap.range r, time D (fun a => ζ ^ a) v ∈ LinearMap.range r) →
    (∀ u v, ω (time D (fun a => ζ ^ a) u) (time D (fun a => ζ ^ a) v) = ω u v) →
    (∀ x u v, ω (weight D x u) v = ω u (weight D x v)) →
    (∀ i j, D.block i = D.block j ↔ ∀ x, preserves D (LinearMap.range r) x → x i = x j) →
    (D.Paired ∧ ∀ t, coefficient D t = 0) ∨
      ∃ i, least D (cups D ω r) i ∧ discrepancy D (cups D ω r) i

end Frontier.RudolphZRoots
