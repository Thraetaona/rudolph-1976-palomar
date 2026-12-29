module

public import Frontier.RudolphHandle4Bridge.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Grid

open Frontier.RudolphPlaquette

abbrev Box (n p q : ℕ) := Fin n × Fin p × Fin q

abbrev Crop {N : ℕ} (D : Forest N) :=
  (i : Fin N) × Box (D.copies i) (D.p i - 1) (D.q i - 1)

def offset (n p q a b c : ℕ) := a + n * (q*b + p*c)

def index (n p q : ℕ) (x : Box n p q) : Fin (n*(p*q)) :=
  ⟨offset n p q x.1 x.2.1 x.2.2 % (n*(p*q)), Nat.mod_lt _
    (Nat.mul_pos (Nat.zero_lt_of_lt x.1.isLt)
      (Nat.mul_pos (Nat.zero_lt_of_lt x.2.1.isLt) (Nat.zero_lt_of_lt x.2.2.isLt)))⟩

def delta (k : Type) [Field k] (b : ℕ) : k :=
  (if b = 0 then 1 else 0) - (if b = 1 then 1 else 0)

def tile (k : Type) [Field k] (a b c : ℕ) : k :=
  if a = 0 then delta k b * delta k c else 0

def Balanced {k : Type} [Field k] (n p q : ℕ) (f : ℕ → ℕ → ℕ → k) : Prop :=
  (∀ a < n, ∀ c < q, (∑ b ∈ Finset.range p, f a b c) = 0) ∧
  (∀ a < n, ∀ b < p, (∑ c ∈ Finset.range q, f a b c) = 0)

abbrev Index_Stmt : Prop :=
  ∀ {n p q : ℕ}, p.Coprime q → Function.Bijective (index n p q) ∧
    (0 < n → 2 ≤ p → p < q → ∀ (k : Type) [Field k] (x : Box n p q),
      corners k (n*p) (n*q) (index n p q x).val = tile k x.1 x.2.1 x.2.2)

abbrev Complete_Stmt : Prop :=
  ∀ {n p q : ℕ} {k : Type} [Field k], 2 ≤ p → p < q →
    Balanced n p q (tile k) ∧
    ∀ f g : ℕ → ℕ → ℕ → k, Balanced n p q f → Balanced n p q g →
      (∀ x : Box n (p-1) (q-1), f x.1 x.2.1 x.2.2 = g x.1 x.2.1 x.2.2) →
      ∀ x : Box n p q, f x.1 x.2.1 x.2.2 = g x.1 x.2.1 x.2.2

abbrev Size_Stmt : Prop :=
  ∀ {N S : ℕ} {D : Forest N}, Numeric D S → S ≠ 0 →
    Fintype.card (Crop D) = Fintype.card (Ix D)

end Frontier.RudolphHandle4Grid
end
