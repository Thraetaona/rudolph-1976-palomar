module

public import Frontier.RudolphWeight8.Proofs
public import Frontier.RudolphTrace8Rims.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphMesh8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphTrace8A Frontier.RudolphTrace8B Frontier.RudolphXHodge
  Frontier.RudolphOriented Frontier.RudolphCircle
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Frontier.RudolphStar8 Frontier.RudolphWeigh8
variable {ι : Type} [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}

open Frontier.RudolphTile8 Frontier.RudolphTrace8Permutation
open scoped Real

open Frontier.RudolphCount8

open Frontier.RudolphWeight8 Frontier.RudolphTrace8Rims
variable {α : Type}

/-- Complete cycles of the stationary vertices of one colour. -/
structure Corners (A u : Equiv.Perm ι) (Q : Type) where
  rim : Q → Finset ι
  k : Q → ℕ
  lt : ∀ q, k q < (rim q).card
  shift : ∀ q, ∀ x ∈ rim q, u x = (A^(k q)) x
  period : ∀ q, ∀ x ∈ rim q, ∀ i : ℕ, (A^i) x = x ↔ (rim q).card ∣ i
  full : ∀ x, (∃ i : ℕ, u x = (A^i) x) → ∃! q, x ∈ rim q

def phase {Q : Type} (c : Corners A u Q) (q : Q) := c.k q / ((c.rim q).card : ℝ)

def sense (b : Bool) (x : ℝ) := if b then x else -x

/-- A is the white permutation, B the third colour, and AB the first.
For pullback we use the inverse action on triangles. Hence the minus
on the AB corner and one possible simultaneous reversal. -/
def Labels (A B u : Equiv.Perm ι) (θ : α → ℝ) :=
  ∃ (Q R S : Type) (_ : Fintype Q) (_ : Fintype R) (_ : Fintype S)
    (a : Corners A u Q) (b : Corners B u R) (c : Corners (A*B) u S)
    (e : (Q ⊕ R ⊕ S) ≃ α) (rev : Bool),
    (∀ q, Angle (sense rev (θ (e (.inl q)))) (phase a q)) ∧
    (∀ r, Angle (sense rev (θ (e (.inr (.inl r))))) (phase b r)) ∧
    (∀ s, Angle (sense rev (θ (e (.inr (.inr s))))) (-phase c s))

def Mesh (d : C₂ X) (w : C(X,X)) (θ : α → ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (A B u : Equiv.Perm ι) (p n : ι → Tri X),
    Weighted d w A B u p n ∧ Labels A B u θ

abbrev Sum_Stmt : Prop :=
  ∀ {ι α : Type} [Fintype ι] [Fintype α] {A B u : Equiv.Perm ι} {θ : α → ℝ},
    Labels A B u θ → value A u + value B u - value (A*B) u = 0 →
    (∑ x, Real.cot (π * θ x)) = 0

abbrev Mesh_Stmt : Prop :=
  ∀ {X α : Type} [TopologicalSpace X] [Fintype α] {θ : α → ℝ}
    {d : C₂ X} {w : C(X,X)} {ω : LinearMap.BilinForm ℝ (H1 ℝ X)},
    reads d ω → Reads ω (pull ℝ w) 0 → Mesh d w θ →
      (∑ x, Real.cot (π * θ x)) = 0

end Frontier.RudolphMesh8
end
