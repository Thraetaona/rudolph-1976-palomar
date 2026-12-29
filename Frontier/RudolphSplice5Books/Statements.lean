module

public import Frontier.RudolphSplice5Derivative.Proofs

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
open Frontier.RudolphSplice5Refit Frontier.RudolphSplice5Shift Frontier.RudolphBook4Frame
  Frontier.RudolphAmbientPatch Frontier.RudolphAmbientSum
open scoped ContDiff
open Frontier.RudolphSplice5Body
open Frontier.RudolphSplice5Choice
open Frontier.RudolphSplice5Coordinates
open Frontier.RudolphSplice5Unary Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides
  Frontier.RudolphBook4Model Frontier.RudolphBook4Axes
namespace Frontier.RudolphSplice5Books

abbrev Unary_Stmt : Prop := ∀ {m : ℕ} (W : Fin m → Chart), Unary W

abbrev Actual_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ W A, Sources G ρ W A → Binary W (occurrence K idx pos)

/-- Arbitrary reindexings, with no injectivity requirement. The loop or
the chart may occur repeatedly, even under the identical index. -/
def Reindexed {m : ℕ} (W : Fin m → Chart) (Y : Fin m → Loop) :=
  ∀ (p : ℕ) (j : Fin p → Fin m) (k : Loop), HasSum (List.ofFn (Y ∘ j)) k →
    SumBook (W ∘ j) k ∧ ∀ {d e r}, Disk k d → RudolphTube.Tube d e r →
      ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < r ∧
        ∃ (s : Bool) (S : Set E) (_ : CompactSpace ↥S)
          (i : C(PiecesOf (W ∘ j),E)) (l : C(↥S × Circle,E)),
            Layout (W ∘ j) e a s ↥S i l

abbrev Subbooks_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ W A, Sources G ρ W A → (∀ j, SmoothChart (W j)) →
      Reindexed W (occurrence K idx pos)

abbrev Complete_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ W A, Sources G ρ W A ∧
      (∀ j, SmoothChart (W j) ∧ Independent (occurrence K idx pos j) (W j)) ∧
      (∀ k, HasSum (List.ofFn (occurrence K idx pos)) k → SumBook W k) ∧
      Reindexed W (occurrence K idx pos)

end Frontier.RudolphSplice5Books
end
