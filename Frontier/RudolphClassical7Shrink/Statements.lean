module

public import Frontier.RudolphClassical7Join.Proofs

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join
namespace Frontier.RudolphClassical7Shrink

def sumLoop (a b : Loop) (z : ℂ) := a z + b z - standard z

abbrev Shrink_Stmt : Prop :=
  ∀ {a b c}, Splice a b c → ∀ U ∈ 𝓝 (standard (-I)),
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Near (push b (-t)) U ∧ Lower (push b (-t))

abbrev Slide_Stmt : Prop :=
  ∀ {a b c}, Splice a b c → Upper a → ∀ t : ℝ, 0 < t → t < 1 →
    Track c (sumLoop a (push b (-t)))

abbrev Left_Stmt : Prop :=
  ∀ {a a' b c c'}, Splice a b c → Splice a' b c' → Upper a → Upper a' →
    Isotopic a a' → Isotopic c c'

end Frontier.RudolphClassical7Shrink
end

