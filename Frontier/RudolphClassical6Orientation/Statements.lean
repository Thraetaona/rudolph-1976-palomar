module

public import Frontier.RudolphClassical6Germ.Proofs
public import Frontier.RudolphAmbientTransport.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth Frontier.RudolphZZNeat
noncomputable section

namespace Frontier.RudolphClassical6Orientation
open Frontier.RudolphAmbientOriented
open scoped ComplexConjugate

abbrev Reverse (d : Loop) := d ∘ conjCLE

abbrev Sign_Stmt : Prop :=
  ∀ k l, Knot k → Knot l → k '' circle1 = l '' circle1 →
    Oriented k l ∨ Oriented k (Reverse l)

abbrev Change_Stmt : Prop :=
  ∀ k d, Disk k d → Knot d ∧ Disk k (Reverse d) ∧
    ∀ z ∈ circle1, tangent (Reverse d) z = -tangent d (conj z)

abbrev Match_Stmt : Prop :=
  ∀ k d, Knot k → Disk k d →
    ∃ b, Neat k b ∧ EqOn b k circle1 ∧ b =ᶠ[𝓝 (0:ℂ)] standard

end Frontier.RudolphClassical6Orientation
end
