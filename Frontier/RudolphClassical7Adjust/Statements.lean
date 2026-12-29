module

public import Frontier.RudolphClassical7Rim.Proofs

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
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim
namespace Frontier.RudolphClassical7Adjust

def Fits (k d : Loop) := ∃ f, Disk k f ∧ ∀ z ∈ circle1, f =ᶠ[𝓝 z] d

abbrev Change_Stmt : Prop :=
  ∀ {k d}, Knot k → Disk k d → ∀ g, Collar k g → Fits k g

abbrev Collars_Stmt : Prop :=
  ∀ {k g}, Knot k → Collar k g → (Fits k g ↔ ToUnknot k)

end Frontier.RudolphClassical7Adjust
end

