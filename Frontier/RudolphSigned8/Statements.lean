module

public import Frontier.RudolphTower8.Proofs
public import Frontier.RudolphForest8A.Proofs

@[expose] public section


set_option maxHeartbeats 2000000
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
open Frontier.RudolphJacobi8 Frontier.RudolphCone8 Frontier.RudolphForest8
namespace Frontier.RudolphSigned8

abbrev Bright_Stmt : Prop :=
  ∀ {k T}, Realizes k T → Round T → Bright k T

abbrev Carry_Stmt : Prop :=
  ∀ {F G}, RudolphAmbientMove.Move F G → ∀ (s : Bool) {T : Chart}, Round T →
    Round ((fun x => F (1,reflect s x)) ∘ T ∘ RudolphSignedBook.flip s)

abbrev Signs_Stmt : Prop :=
  ∀ k (R : Representative k), ∀ᶠ ρ in 𝓝[>] (0:ℝ), Realized R ρ ∧
    ∀ s : Bool, ∃ T, Realizes (sign s k) T ∧ Round T ∧
      (∃ h, Transports (model R.a ρ R.ts) T (1/4) s h) ∧
      ∃ A, Marked T (1/4) 0 A ∧ Traces A R.ts 0

abbrev Sources_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ W A, RudolphBookActual.Sources G ρ W A ∧
      ∀ j, Round (W j) ∧ Bright (occurrence K idx pos j) (W j)


end Frontier.RudolphSigned8
end
