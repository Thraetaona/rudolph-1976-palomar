module

public import Frontier.RudolphClassical7Port.Proofs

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port
namespace Frontier.RudolphClassical7Join

def Near (b : Loop) (U : Set E) :=
  ∀ z ∈ circle1, (b z ∈ U ∧ standard z ∈ U) ∨ ∀ᶠ y in 𝓝 z, y ∈ circle1 → b y = standard y

def graft (H : Family) (w : ℂ) (b : Loop) (p : ℝ × ℂ) :=
  tube H w (p.1,b p.2)

abbrev Graft_Stmt : Prop :=
  ∀ {H : Family} {w U b}, Run H → Port H (tube H w) U → Knot b →
    Near b U → Run (graft H w b)

/-- The moving strand may cross either hemisphere at intermediate times. -/
abbrev Carry_Stmt : Prop :=
  ∀ {a a'}, Knot a → Isotopic a a' →
    (∀ᶠ y in 𝓝 (-I), y ∈ circle1 → a y = standard y) →
    (∀ᶠ y in 𝓝 (-I), y ∈ circle1 → a' y = standard y) →
    ∃ U ∈ 𝓝 (standard (-I)), ∀ b, Knot b → Near b U →
      Track (fun z => a z + b z - standard z) (fun z => a' z + b z - standard z)

end Frontier.RudolphClassical7Join
end

