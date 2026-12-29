module

public import Frontier.RudolphBookSlots.Proofs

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

open Frontier.RudolphBookSlots
namespace Frontier.RudolphBookAnnuli

abbrev Radial := ↥(Icc (1/4:ℝ) (1/2))
abbrev Rings (n : ℕ) := Fin n × Circle × Radial

def longitude (s : Bool) (z : Circle) := if s then z else z⁻¹

def location (p q : ℕ) (s : Bool) (v z : Circle) (r : Radial) :=
  normal p q (longitude s z,(r.val:ℂ)*v)

def rate (p q : ℕ) (b : ℝ) (s : Bool) (r : Radial) :=
  oriented s ((2 - 4 * r.val) * b + (4 * r.val - 1) * (1/(p*q:ℝ)))

/-- The annuli lie on the actual phase-one page. In the inverse parametrization
the longitude is reversed, and the normal clock is unchanged. -/
structure Annuli {X : Type} [TopologicalSpace X] (D : Book X)
    (n p q : ℕ) (b : ℝ) (s : Bool) where
  c : Circle
  slots : Slots n c
  place : C(↥(shell p q),X)
  embeds : Function.Injective place
  chart : C(Rings n,X)
  inj : Function.Injective chart
  inPage : ∀ x, D.phase (chart x) = 1
  inside : ∀ j z r, ∃ y, y.val = location p q s (slots.label j) z r ∧
    chart (j,z,r) = place y
  all : ∀ v z r y, y.val = location p q s v z r → D.phase (place y) = 1 →
    ∃ j, slots.label j = v ∧ chart (j,z,r) = place y
  moves : ∀ (k : ℕ) j z r, D.flow.go (k,chart (j,z,r)) =
    chart (slots.step^[k] j,cis ((k/(n:ℝ)) * rate p q b s r) * z,r)
  after : ∀ j z r, D.flow.go (n,chart (j,z,r)) =
    chart (j,cis (rate p q b s r) * z,r)

abbrev Annuli_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {D : Book X} {n p q : ℕ},
    0 < n → 0 < p → p.Coprime q → ∀ {b C}, Pattern p q b C → Includes C D n →
    ∀ s, Nonempty (Annuli D n p q b s)

abbrev Endpoints_Stmt : Prop :=
  ∀ p q b s r, (r.val = 1/4 → rate p q b s r = oriented s b) ∧
    (r.val = 1/2 → rate p q b s r = oriented s (1/(p*q:ℝ)))

end Frontier.RudolphBookAnnuli
end
