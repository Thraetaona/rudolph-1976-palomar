module

public import Frontier.RudolphZZCochain.Statements
public import Frontier.RudolphZZEichlerDivisors.Proofs
public import Frontier.RudolphSmooth.Statements
public import Mathlib.Data.Finset.Sort

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFinish
open Frontier.RudolphTowers Frontier.RudolphTrace Frontier.RudolphWinding
  Frontier.RudolphReduction Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphZRoots Frontier.RudolphZEnds Frontier.RudolphXHodge
  Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphEichlerDivisors
  Frontier.RudolphSmooth

noncomputable section
open scoped Classical

variable {n m N : ℕ} (D : Forest N)

/-- Recover the complete ordered list of (winding, slope) using the
increasing copy counts. The extra copy coordinate is discarded after sorting. -/
def instructions (t : Profile) : List (ℕ × ℕ) :=
  ((t.image fun z => toLex (z.1, toLex z.2)).sort (· ≤ ·)).map fun z => ofLex (ofLex z).2

abbrev Root := {i : Fin N // D.root i = i}

/-- Each occurrence is sent to its own root. The knot is always the original
positive knot before mirroring. The representative for each instruction list
must work simultaneously at every root with this list. -/
structure Names (K : Fin n → Loop) (idx : Fin m → Fin n) (pos : Fin m → Bool) where
  root : Fin m ≃ Root D
  sign : ∀ j, D.positive (root j).val = pos j
  build : List (ℕ × ℕ) → Loop
  knot : ∀ j, Isotopic (K (idx j)) (build (instructions (profile D (root j).val)))

abbrev Count_Stmt : Prop :=
  ∀ {n m N : ℕ} (D : Forest N) (K : Fin n → Loop) (idx : Fin m → Fin n)
    (pos : Fin m → Bool), (∀ i j, Isotopic (K i) (K j) → i = j) →
    Names D K idx pos → D.Paired → ∀ i, count idx pos i = 0

/-- The global divisor, jet and Euler inputs are on the invariant components.
The basis action lives on the very space produced by the cut, and the bijection
identifies each fixed place and its angle with a single prescribed center. -/
def Return {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : (Fin N → K) →ₗ[K] V) (i : Fin N) (ℓ S : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ (B C : Type) (_ : AddCommGroup B) (_ : Module (ZMod ℓ) B) (_ : Finite B)
    (_ : AddCommGroup C) (_ : Module (ZMod ℓ) C) (_ : Finite C)
    (s r : ℕ) (T : B →ₗ[ZMod ℓ] B) (P : Points D F i ℓ s r T C),
    S ∣ s ∧ ℓ.Coprime s ∧
  ∃ (X M Y H : Type) (_ : AddCommGroup X) (_ : Module ℝ X) (_ : AddCommGroup M)
    (_ : Module ℝ M) (_ : FiniteDimensional ℝ M) (_ : AddCommGroup Y) (_ : Module ℝ Y)
    (_ : AddCommGroup H) (_ : Module ℝ H) (_ : FiniteDimensional ℝ H)
    (ω : LinearMap.BilinForm ℝ H) (J : H ≃ₗ[ℝ] H) (U : Module.End ℝ H),
    ω.Nondegenerate ∧ Compatible ω J U ∧ Nonempty (Cutting X M Y ω U) ∧
  ∃ (h : ℕ) (A : Fin h → Atlas),
    let L := fun i => (A i).curve
    Nonempty (Action L J U) ∧
    ∃ e : (Σ a, FixedPlace (L a)) ≃ Center P,
      ∀ p, ((L p.1).place p.2.val).angle = turn P (e p)

abbrev Exclude_Stmt : Prop :=
  ∀ {n : ℕ} (D : Forest n) {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : (Fin n → K) →ₗ[K] V) (i : Fin n) (ℓ S : ℕ) [Fact ℓ.Prime],
    Return D F i ℓ S → ¬ mismatch D F i ℓ S

/-- Algebraic target. The smooth proposition Rudolph is distinct.
This result constructs the connecting map and representatives, eliminates
the mismatch, pairs whole towers and counts occurrences by isotopy class. -/
abbrev Finish_Stmt : Prop :=
  ∀ S : ℕ, S ≠ 0 →
  ∃ ℓ : ℕ, ∃ _ : Fact ℓ.Prime, 3 < ℓ ∧ (ℓ : ZMod S) = -1 ∧
  ∃ ζ : GaloisField ℓ 2, orderOf ζ = S ∧
  ∀ {N : ℕ} (D : Forest N), Numeric D S →
  ∃ rev : Equiv.Perm (Ix D), (∀ a, (rev a).1 = a.1) ∧
    (∀ a, ζ ^ a.2.val * ζ ^ (rev a).2.val = 1) ∧
    (∀ a, frobeniusEquiv (GaloisField ℓ 2) ℓ (ζ ^ a.2.val) = ζ ^ (rev a).2.val) ∧
  let k := GaloisField ℓ 2
  ∀ {X Y Z B R C I A L : Type} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R]
    [AddCommGroup C] [Module k C] [Finite I] [AddCommGroup A] [Module k A]
    [AddCommGroup L] [Module k L]
    (ω : LinearMap.BilinForm k (Space D k)) (f : X →ₗ[k] Space D k)
    (P : RudolphCochain.Pair Y Z B R C f), RudolphCochain.Cups P I A L ω →
    ω.Nondegenerate →
    (∀ v, rev.arrowCongr (frobeniusEquiv k ℓ).toEquiv v ∈ LinearMap.range f ↔
      v ∈ LinearMap.range f) →
    (∀ v ∈ LinearMap.range f, time D (fun a => ζ ^ a) v ∈ LinearMap.range f) →
    (∀ u v, ω (time D (fun a => ζ ^ a) u) (time D (fun a => ζ ^ a) v) = ω u v) →
    (∀ x u v, ω (weight D x u) v = ω u (weight D x v)) →
    (∀ i j, D.block i = D.block j ↔ ∀ x, preserves D (LinearMap.range f) x → x i = x j) →
    (∀ i, least D (cups D ω f) i → Return D (cups D ω f) i ℓ S) →
    D.Paired ∧ (∀ t, coefficient D t = 0) ∧
    ∀ {n m : ℕ} (K : Fin n → Loop) (a : Fin n → ℤ) (idx : Fin m → Fin n)
      (pos : Fin m → Bool), (∀ i j, Isotopic (K i) (K j) → i = j) →
      Names D K idx pos → (∀ i, count idx pos i = a i) → ∀ i, a i = 0

end
end Frontier.RudolphFinish
