module

public import Frontier.RudolphBook4Graph.Proofs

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
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Graph Frontier.RudolphPatternChart
open Filter
namespace Frontier.RudolphBook4Bridge

abbrev Ann := I × Circle

/-- Connector annulus times a meridian. Its outer end has the chosen book
coordinates and its inner end has only a controlled longitude. -/
structure Bridge (T : Chart) (R : ℝ) (e : Local) (a : ℝ)
    (j : C(Ann × Circle,E)) (q : C(Torus,Circle)) : Prop where
  inj : Function.Injective j
  cover : outer e a = RudolphBookSatellite.outside T R ∪ range j
  endcap : ∀ t z w, j ((t,z),w) ∈ RudolphBookSatellite.outside T R ↔ t = 0
  start : ∀ z w, j ((0,z),w) = ray T (z,w) R
  base : Fiberwise q ∧ Untwisted q
  along : Along e a j (fun z => (1,z)) q

abbrev Bridge_Stmt : Prop :=
  ∀ {k d e r}, Disk k d → RudolphTube.Tube d e r →
    ∀ {T R}, RudolphBookSatellite.Tube T R → Independent k T →
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ j q, Bridge T R e a j q

end Frontier.RudolphBook4Bridge
end
