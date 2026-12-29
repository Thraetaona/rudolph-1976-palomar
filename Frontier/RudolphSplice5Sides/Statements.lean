module

public import Frontier.RudolphSplice5Symmetry.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphCapPage
namespace Frontier.RudolphSplice5Sides

/-- A decomposition, with no restriction on the shape of the ambient region. -/
structure Deck {m : ℕ} (W : Fin m → Chart) (X : Set E)
    {P : Type} [TopologicalSpace P] (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) :
    Prop where
  left : Function.Injective i
  right : Function.Injective j
  cover : X = range i ∪ range j
  seam : ∀ (k : Fin m) (x : Piece W k) (u : P) (v : Circle),
    i ⟨k,x⟩ = j (u,v) → ∃ z : Circle, x.val = face (W k) z v ∧
      ∀ (w : Circle) (y : Piece W k), y.val = face (W k) z w → i ⟨k,y⟩ = j (u,w)

def Carries {P : Type} [TopologicalSpace P] (j : C(P × Circle,E))
    (u : Circle → E) := ∃ y, ∀ w, j (y,w) = u w

def Signed {m : ℕ} (W : Fin m → Chart) (T : Chart) (R : ℝ) :=
  ∃ (s : Bool) (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
    (i : C(PiecesOf W,E)) (j : C(P × Circle,E)),
      Deck W (outside T R) i j ∧ ∀ z, Carries j (fun w => ray T (z,orient s w) R)

def Standardized {m : ℕ} (W : Fin m → Chart) (T : Chart) (R : ℝ) :=
  ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
    (i : C(PiecesOf W,E)) (j : C(P × Circle,E)), Built W T R P i j

abbrev Sides_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {T R}, (∀ j, Reversible (W j)) →
    Signed W T R → Standardized W T R

abbrev Move_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {T R}, Standardized W T R →
    ∀ f : E → E, ContinuousOn f (outside T R) → InjOn f (outside T R) →
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (i : C(PiecesOf W,E)) (j : C(P × Circle,E)),
        Deck W (f '' outside T R) i j ∧ ∀ z, Carries j (fun w => f (ray T (z,w) R))

end Frontier.RudolphSplice5Sides
end
