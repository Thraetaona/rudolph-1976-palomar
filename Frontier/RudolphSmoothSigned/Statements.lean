module

public import Frontier.RudolphSmoothForest.Proofs
public import Frontier.RudolphZZZFinish.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped Classical
open Frontier.RudolphSmooth
open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify
open Frontier.RudolphFinish Frontier.RudolphTrace
open Frontier.RudolphSmoothProfile Frontier.RudolphTowers Frontier.RudolphWinding
open Frontier.RudolphZRoots Frontier.RudolphXPage
open Frontier.RudolphSmoothForest Frontier.RudolphYLine

namespace Frontier.RudolphSmoothSigned

variable {n m N : ℕ}

/-- All labels use the very same measured series for repeated occurrences.
Their oriented braid representatives can be taken at any good radii. -/
structure Diagram (K : Fin n → Loop) (idx : Fin m → Fin n) (pos : Fin m → Bool) where
  rep : ∀ i, Representative (K i)
  N : ℕ
  S : ℕ
  D : Forest N
  nz : S ≠ 0
  label : Realizes (fun j => spine (rep (idx j)).ts) pos D S
  codeAt : ∀ j, instructions (profile D (label.root j).val) = RudolphSmoothDetour.code (rep (idx j)).ts
  names : Names D K idx pos
  root : names.root = label.root
  signed : ∀ j ρ, let r := rep (idx j)
    RudolphSmoothBraids.Good r.y r.r ρ →
    let b := RudolphSmoothBraids.braid r.m r.y ρ
    Knot (if pos j then b else inverse b) ∧
    Isotopic (occurrence K idx pos j) (if pos j then b else inverse b)

abbrev Signed_Stmt : Prop :=
  ∀ {n m : ℕ} (K : Fin n → Loop) (idx : Fin m → Fin n) (pos : Fin m → Bool),
    (∀ i, Algebraic (K i)) → (∀ i, ¬ Isotopic (K i) standard) →
    Nonempty (Diagram K idx pos)

def marked (D : Forest N) {k : Type} [Field k] (P : Submodule k (Space D k)) : Forest N :=
  recolor D (Classical.choose (blocks D P))

/-- Coordinates and the reciprocal permutation are chosen before the
restriction map. Blocks are computed from the map, without a block hypothesis. -/
abbrev Split_Stmt : Prop :=
  ∀ {n m : ℕ} (K : Fin n → Loop) (a : Fin n → ℤ) (idx : Fin m → Fin n)
    (pos : Fin m → Bool), (∀ i, Algebraic (K i)) → (∀ i, ¬ Isotopic (K i) standard) →
    (∀ i j, Isotopic (K i) (K j) → i = j) → (∀ i, count idx pos i = a i) →
  ∃ (G : Diagram K idx pos) (ℓ : ℕ) (_ : Fact ℓ.Prime), 3 < ℓ ∧
    (ℓ : ZMod G.S) = -1 ∧ (2 : ZMod ℓ) ≠ 0 ∧ (G.S : ZMod ℓ) ≠ 0 ∧
  ∃ ζ : GaloisField ℓ 2, orderOf ζ = G.S ∧
    Cable G.D (fun a => orderOf (ζ ^ a)) ∧
    (∀ a b : Ix G.D, ζ ^ a.2.val = ζ ^ b.2.val → a.2.val = b.2.val) ∧
  ∃ rev : Equiv.Perm (Ix G.D), (∀ a, (rev a).1 = a.1) ∧
    (∀ a, ζ ^ a.2.val * ζ ^ (rev a).2.val = 1) ∧
    (∀ a, frobeniusEquiv (GaloisField ℓ 2) ℓ (ζ ^ a.2.val) = ζ ^ (rev a).2.val) ∧
  let k := GaloisField ℓ 2
  ∀ {X Y Z B R C I A L : Type} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R]
    [AddCommGroup C] [Module k C] [Finite I] [AddCommGroup A] [Module k A]
    [AddCommGroup L] [Module k L]
    (ω : LinearMap.BilinForm k (Space G.D k)) (f : X →ₗ[k] Space G.D k)
    (P : RudolphCochain.Pair Y Z B R C f), RudolphCochain.Cups P I A L ω →
    ω.Nondegenerate →
    (∀ v, rev.arrowCongr (frobeniusEquiv k ℓ).toEquiv v ∈ LinearMap.range f ↔
      v ∈ LinearMap.range f) →
    (∀ v ∈ LinearMap.range f, time G.D (fun a => ζ ^ a) v ∈ LinearMap.range f) →
    (∀ u v, ω (time G.D (fun a => ζ ^ a) u) (time G.D (fun a => ζ ^ a) v) = ω u v) →
    (∀ x u v, ω (weight G.D x u) v = ω u (weight G.D x v)) →
    let D := marked G.D (LinearMap.range f)
    (∀ i, least D (cups D ω f) i → Return D (cups D ω f) i ℓ G.S) →
    D.Paired ∧ (∀ t, coefficient D t = 0) ∧ ∀ i, a i = 0

end Frontier.RudolphSmoothSigned
end
