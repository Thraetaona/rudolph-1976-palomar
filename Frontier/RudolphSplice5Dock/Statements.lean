module

public import Frontier.RudolphSplice5Union.Proofs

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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union
namespace Frontier.RudolphSplice5Dock

def Port (T : Chart) (a : ℝ) (f : E → E) (v : Circle → E) :=
  ∃ z, ∀ w, f (ray T (z,w) a) = v w

/-- A placement of the two exteriors and the intervening strip. Its
conditions involve only the two peripheral tori, never the leaf pieces. -/
structure Placement (T U V : Chart) (a b c : ℝ) (f g : E → E)
    {Q : Type} [TopologicalSpace Q] (F : C(Q × Circle,E)) : Prop where
  left : ContinuousOn f (outside T a) ∧ InjOn f (outside T a)
  right : ContinuousOn g (outside U b) ∧ InjOn g (outside U b)
  separate : Disjoint (f '' outside T a) (g '' outside U b)
  middle : Function.Injective F
  cover : outside V c = (f '' outside T a ∪ g '' outside U b) ∪ range F
  hit : ∀ y v, F (y,v) ∈ f '' outside T a ∪ g '' outside U b →
    Port T a f (fun w => F (y,w)) ∨ Port U b g (fun w => F (y,w))
  rim : ∀ z, let v := fun w => ray V (z,w) c
    (Port T a f v ∨ Port U b g v) ∨ Carries F v

def Positioned {p q : ℕ} (A : Fin p → Chart) (B : Fin q → Chart) (k : Loop) :=
  ∃ T U V a b c, RudolphSplice5Sides.Signed A T a ∧ RudolphSplice5Sides.Signed B U b ∧
    Tube V c ∧ Independent k V ∧ ∃ (f g : E → E) (Q : Type) (_ : TopologicalSpace Q) (_ : CompactSpace Q)
      (F : C(Q × Circle,E)), Placement T U V a b c f g F

def Prepare {m : ℕ} (W : Fin m → Chart) (Y : Fin m → Loop) : Prop :=
  ∀ (p q : ℕ) (j : Fin (p+q) → Fin m), Function.Injective j →
    let x := j ∘ Fin.castAdd q
    let y := j ∘ Fin.natAdd p
    ∀ a b c, HasSum (List.ofFn (Y ∘ x)) a → HasSum (List.ofFn (Y ∘ y)) b →
      Splice a b c → SumBook (W ∘ x) a → SumBook (W ∘ y) b →
        Positioned (W ∘ x) (W ∘ y) c

abbrev Combine_Stmt : Prop :=
  ∀ {p q : ℕ} {W : Fin (p+q) → Chart} {k}, (∀ j, Reversible (W j)) →
    Positioned (W ∘ Fin.castAdd q) (W ∘ Fin.natAdd p) k → SumBook W k

abbrev Prepare_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {Y}, (∀ j, Reversible (W j)) →
    Prepare W Y → Binary W Y

abbrev Transfer_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ W A, Sources G ρ W A →
      (∀ j, Reversible (W j)) ∧
        (Prepare W (occurrence K idx pos) → Binary W (occurrence K idx pos))

end Frontier.RudolphSplice5Dock
end
