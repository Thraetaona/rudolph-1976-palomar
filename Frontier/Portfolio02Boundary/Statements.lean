module

public import Frontier.Portfolio02Packets.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.Portfolio02Boundary

noncomputable section

open Frontier.Portfolio02Packets
open Finset Frontier.Review02Levine

/-- Each member of X carries an honest character on the interior group H.
    Splitting along the r summands gives p^k copies of the same labelled
    collection Y via an actual bijection. A single copy has nonzero
    self-linking. The character order in the interior can increase. -/
def BoundaryFamily (B : Pairing) (p d r : ℕ) {H : Type} [AddCommGroup H]
    (u : (Fin r → B.A) →+ H) : Prop :=
  ∃ (k : ℕ) (X Y : Type) (_ : Fintype X) (_ : Fintype Y),
    0 < k ∧ Nonempty X ∧ Nonempty Y ∧
    ∃ (χ : X → H →+ T) (a : Y → B.A) (e : X × Fin r ≃ Fin (p^k) × Y),
      (∀ i y, p^d • χ i y = 0) ∧
      (∀ i v, χ i (u v) = ∑ j, B.b (a (e (i,j)).2) (v j)) ∧
      (∑ y, B.b (a y) (a y)) ≠ 0

/-- Signed tallies are not enough to assemble manifolds. This target
    converts entrywise counts into an honest label-preserving bijection. -/
abbrev Arrange_Stmt : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] (X Y : Type) [Fintype X] [Fintype Y]
    (f : X → A) (g : Y → A), (∀ a, (∑ x, if f x = a then (1:ℤ) else 0) =
      ∑ y, if g y = a then (1:ℤ) else 0) → ∃ e : X ≃ Y, ∀ x, g (e x) = f x

/-- No metabolizer, signature vanishing, or isotropy hypothesis.
    Even a lower bound on the size of the boundary image suffices. -/
abbrev LargeImage_Stmt : Prop :=
  ∀ (B : Pairing) (p m r d : ℕ), p.Prime → p % 4 = 3 → m % 2 = 1 → Nat.card B.A = p^m →
    0 < r → ∀ (H : Type) [AddCommGroup H] [Finite H], Nat.card H = p^d →
    ∀ (u : (Fin r → B.A) →+ H), Nat.card u.ker ≤ Nat.card u.range → BoundaryFamily B p d r u

/-- The actual algebraic representative, arbitrary interior p-group and
    the two order equalities and exactness supplied by disk duality. -/
abbrev DiskBoundary_Stmt : Prop :=
  Seifert.five.Four ∧ ∀ V : Seifert, V.Related Seifert.five →
  ∀ B : Pairing, Nat.card B.A = 3 ^ multiplicity 3 V.det →
  ∀ (J₀ J₁ H J₂ : Type) [AddCommGroup J₀] [AddCommGroup J₁] [AddCommGroup H]
    [AddCommGroup J₂] [Finite J₀] [Finite J₁] [Finite H] [Finite J₂],
  ∀ (d : ℕ) (i : J₀ →+ J₁) (δ : J₁ →+ (Fin 4 → B.A)) (u : (Fin 4 → B.A) →+ H)
    (v : H →+ J₂), Nat.card H = 3^d → Nat.card J₀ = Nat.card J₂ →
    Nat.card J₁ = Nat.card H → Function.Injective i → i.range = δ.ker →
    δ.range = u.ker → u.range = v.ker → Function.Surjective v →
      BoundaryFamily B 3 d 4 u

end

end Frontier.Portfolio02Boundary

