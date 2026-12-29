module

public import Frontier.RudolphBook4Atoms.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
open Frontier.RudolphBook4Model
namespace Frontier.RudolphBook4Induct

/-- The only remaining construction for these particular charts: combine
two disjoint lists at a positioned splice. The two lists may have equal
loop values or contain a repeated label. No disk or disk tube occurs here. -/
def Binary {m : ℕ} (W : Fin m → Chart) (Y : Fin m → Loop) : Prop :=
  ∀ (p q : ℕ) (j : Fin (p+q) → Fin m), Function.Injective j →
    let x := j ∘ Fin.castAdd q
    let y := j ∘ Fin.natAdd p
    ∀ a b c, HasSum (List.ofFn (Y ∘ x)) a → HasSum (List.ofFn (Y ∘ y)) b →
      Splice a b c → SumBook (W ∘ x) a → SumBook (W ∘ y) b → SumBook (W ∘ j) c

abbrev Assemble_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {Y : Fin m → Loop},
    (∀ j, RudolphBookSatellite.Tube (W j) (1/4) ∧ Independent (Y j) (W j)) →
    Binary W Y → ∀ k, HasSum (List.ofFn Y) k → SumBook W k

abbrev Family_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ W A, RudolphBookActual.Sources G ρ W A ∧
      (∀ j, SmoothChart (W j) ∧ Independent (occurrence K idx pos j) (W j)) ∧
      ∀ k, HasSum (List.ofFn (occurrence K idx pos)) k → Binary W (occurrence K idx pos) →
        SumBook W k ∧ ∀ {d e r}, Disk k d → RudolphTube.Tube d e r →
          ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < r ∧
            ∃ (s : Bool) (S : Set E) (_ : CompactSpace ↥S)
              (i : C(PiecesOf W,E)) (j : C(↥S × Circle,E)), Layout W e a s ↥S i j

end Frontier.RudolphBook4Induct
end
