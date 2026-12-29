module

public import Frontier.RudolphSplice5Sides.Proofs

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides
namespace Frontier.RudolphSplice5Union

/-- A disjoint union along positions, even when two entries of W coincide. -/
abbrev Append_Stmt : Prop :=
  ∀ {p q : ℕ} {W : Fin (p+q) → Chart} {X Y : Set E} {P Q : Type}
    [TopologicalSpace P] [TopologicalSpace Q] [CompactSpace P] [CompactSpace Q]
    {i : C(PiecesOf (W ∘ Fin.castAdd q),E)} {j : C(P × Circle,E)}
    {f : C(PiecesOf (W ∘ Fin.natAdd p),E)} {g : C(Q × Circle,E)},
    Deck (W ∘ Fin.castAdd q) X i j → Deck (W ∘ Fin.natAdd p) Y f g → Disjoint X Y →
    ∃ (S : Set E) (_ : CompactSpace ↥S) (I : C(PiecesOf W,E)) (J : C(↥S × Circle,E)),
      Deck W (X ∪ Y) I J ∧ ∀ u, Carries j u ∨ Carries g u → Carries J u

/-- The new product can meet a piece directly, but then its entire orbit
agrees with an existing product orbit, with the same parameter. -/
def Attaches {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (X : Set E) (j : C(P × Circle,E)) (g : C(Q × Circle,E)) :=
  ∀ y v, g (y,v) ∈ X → Carries j (fun w => g (y,w))

abbrev Attach_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {X : Set E} {P Q : Type}
    [TopologicalSpace P] [TopologicalSpace Q] [CompactSpace P] [CompactSpace Q]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)} {g : C(Q × Circle,E)},
    Deck W X i j → Function.Injective g → Attaches X j g →
    ∃ (S : Set E) (_ : CompactSpace ↥S) (J : C(↥S × Circle,E)),
      Deck W (X ∪ range g) i J ∧ ∀ u, Carries j u ∨ Carries g u → Carries J u

end Frontier.RudolphSplice5Union
end
