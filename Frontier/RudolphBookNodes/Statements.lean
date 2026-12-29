module

public import Frontier.RudolphBookAnnuli.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate

open Frontier.RudolphSignedBook Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing
open Frontier.RudolphCapPage

open Frontier.RudolphBookScale Frontier.RudolphBookTrace Frontier.RudolphBookSum
open Frontier.RudolphFilled

open Frontier.RudolphBookActual

open Frontier.RudolphBookAnnuli Frontier.RudolphTowers Frontier.RudolphSmoothSigned
namespace Frontier.RudolphBookNodes

def turns (a : Angle) : ℝ := (a.1:ℝ) / a.2

def Geometry {X : Type} [TopologicalSpace X] (D : Book X) {N : ℕ} (F : Forest N) : Prop :=
  ∀ i, ∃ b, Nonempty (Annuli D (F.copies i) (F.p i) (F.q i) b (F.positive (F.root i))) ∧
    ∀ r, (r.val = 1/4 → rate (F.p i) (F.q i) b (F.positive (F.root i)) r =
      turns (F.incoming i)) ∧ (r.val = 1/2 →
      rate (F.p i) (F.q i) b (F.positive (F.root i)) r = turns (F.outgoing i))

abbrev Nodes_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : Diagram K idx pos) {X : Type} [TopologicalSpace X] {D : Book X},
    History G D → Geometry D G.D

end Frontier.RudolphBookNodes
end
