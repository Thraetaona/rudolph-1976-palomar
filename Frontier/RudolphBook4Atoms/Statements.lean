module

public import Frontier.RudolphBook4Signs.Proofs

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
open Frontier.RudolphAmbientMove Frontier.RudolphAmbientTransport
namespace Frontier.RudolphBook4Atoms

abbrev Nil_Stmt : Prop := ∀ W : Fin 0 → Chart, SumBook W standard

abbrev One_Stmt : Prop :=
  ∀ W : Fin 1 → Chart, ∀ {k}, RudolphBookSatellite.Tube (W 0) (1/4) →
    Independent k (W 0) → SumBook W k

abbrev Move_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k l}, Isotopic k l →
    SumBook W k → SumBook W l

end Frontier.RudolphBook4Atoms
end
