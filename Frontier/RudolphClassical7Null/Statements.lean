module

public import Frontier.RudolphClassical7Monoid.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Triple
  Frontier.RudolphClassical7Double Frontier.RudolphClassical6Shell
  Frontier.RudolphAmbientOriented
open scoped Classical
open Frontier.RudolphClassical7Monoid
namespace Frontier.RudolphClassical7Null

def Slice (x : Orbits) : Prop := ToUnknot (rep x)
def back (x : Orbits) := cls (inverse (rep x))

/-- Deletion of a slice factor, stated using the original proper disks. -/
def Delete : Prop :=
  ∀ a b c, Splice a b c → ∀ d e, Disk a d → Disk c e → ∃ f, Disk b f

abbrev Inverse_Stmt : Prop :=
  (∀ x, Slice (x + back x)) ∧ (∀ x y, back (x+y) = back x + back y) ∧
  (∀ x, Slice x → Slice (back x))

abbrev Slice_Stmt : Prop :=
  (∀ {k}, Knot k → (Slice (cls k) ↔ ∃ d, Disk k d)) ∧ Slice 0

abbrev Delete_Stmt : Prop :=
  Delete ↔ ∀ x y, Slice x → (Slice (x+y) ↔ Slice y)

end Frontier.RudolphClassical7Null
end

