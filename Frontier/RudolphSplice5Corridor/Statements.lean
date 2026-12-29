module

public import Frontier.RudolphSplice5Ring.Proofs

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
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift Frontier.RudolphSplice5Unary
  Frontier.RudolphBook4Angle Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Bridge Frontier.RudolphCapPage Frontier.RudolphDiskExterior
  Frontier.RudolphMeridianLog Frontier.RudolphCircle
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Ring
namespace Frontier.RudolphSplice5Corridor

abbrev Graph_Stmt : Prop :=
  ∀ {k e r}, RudolphSplice5Ring.Ring k e r →
    ∀ {T R}, RudolphBookSatellite.Tube T R → Independent k T →
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ g q, Graph T R e a g q

abbrev Bridge_Stmt : Prop :=
  ∀ {k e r}, RudolphSplice5Ring.Ring k e r →
    ∀ {T R}, RudolphBookSatellite.Tube T R → Independent k T →
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ j q, Bridge T R e a j q

abbrev Shear_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {d e r}, RudolphSplice5Ring.Ring d e r →
    ∀ {a}, 0 < a → a < r → ∀ {P : Type} [TopologicalSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Parts W e a P i j →
    ∀ {u : Circle → P} {q}, Along e a j u q → Fiberwise q → Untwisted q →
    ∃ i' j', Unmarked W e a P i' j'

abbrev Corridor_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k e r}, SumBook W k → RudolphSplice5Ring.Ring k e r →
    ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a ∧ a < r ∧
      ∃ (S : Set E) (_ : CompactSpace ↥S)
        (i : C(PiecesOf W,E)) (j : C(↥S × Circle,E)), Unmarked W e a ↥S i j

end Frontier.RudolphSplice5Corridor
end
