module

public import Frontier.RudolphBookActual.Proofs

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
namespace Frontier.RudolphBookSlots

structure Slots (n : ℕ) (c : Circle) where
  label : Fin n → Circle
  step : Fin n → Fin n
  one : ∀ j, c * label j ^ n = 1
  injective : Function.Injective label
  onto : ∀ z, c * z^n = 1 → ∃ j, label j = z
  turn : ∀ (k : ℕ) j, label (step^[k] j) = cis (k / (n:ℝ)) * label j
  cycle : ∀ j, step^[n] j = j
  reaches : ∀ i j, ∃ k : ℕ, step^[k] i = j

abbrev Slots_Stmt : Prop := ∀ n : ℕ, 0 < n → ∀ c : Circle, Nonempty (Slots n c)

end Frontier.RudolphBookSlots
end
