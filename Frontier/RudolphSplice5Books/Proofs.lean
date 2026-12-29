module

public import Frontier.RudolphSplice5Books.Statements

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

theorem unary : Unary_Stmt := framing bare

theorem actual : Actual_Stmt := by
  intro n m K idx pos G
  filter_upwards [RudolphSplice5Unary.actual G] with ρ h
  intro W A src
  exact (h W A src).2 (unary W)

theorem subbooks : Subbooks_Stmt := by
  intro n m K idx pos G
  filter_upwards [RudolphSplice5Symmetry.occurrences G] with ρ h
  intro W A src sm p j k hs
  have b : Binary (W ∘ j) (occurrence K idx pos ∘ j) :=
    RudolphSplice5Unary.binary (fun i => h W A src (j i)) (unary (W ∘ j)) _
  have sum := assemble (fun i =>
    ⟨(src.1.2 (j i)).1.1.1,RudolphBook4Model.independent (src.1.2 (j i)).1 (sm (j i))⟩) b k hs
  exact ⟨sum,RudolphBook4Join.layout sum (fun i => (src.1.2 (j i)).1.1)⟩

theorem complete : Complete_Stmt := by
  intro n m K idx pos G
  filter_upwards [RudolphBook4Signs.sources G,subbooks G] with ρ h s
  obtain ⟨W,A,src,ind⟩ := h
  have b := s W A src (fun i => (ind i).1)
  exact ⟨W,A,src,ind,fun k hs => (b m id k hs).1,b⟩

end Frontier.RudolphSplice5Books
end
