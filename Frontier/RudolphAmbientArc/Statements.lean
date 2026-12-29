module

public import Frontier.RudolphAmbient.Proofs
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientArc
open Frontier.RudolphAmbient Frontier.RudolphAmbientMove

def ArcMove (a b : ℝ → E) : Prop :=
  ∃ F G, Move F G ∧ ∀ᶠ s in 𝓝 (0:ℝ), F (1,a s) = b s

/-- Straighten arbitrary oriented parametrized germs by ambient isotopy.
No injectivity away from the center is needed. -/
abbrev Arc_Stmt : Prop :=
  ∀ H : ℝ × ℝ → E,
    (∀ t ∈ J, (∀ᶠ p in 𝓝 (t,0), ContDiffAt ℝ ∞ H p ∧ H p ∈ sphere3) ∧
      deriv (fun s => H (t,s)) 0 ≠ 0) →
    ArcMove (fun s => H (0,s)) (fun s => H (1,s))

def Germ (a : ℝ → E) : Prop :=
  (∀ᶠ s in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ a s ∧ a s ∈ sphere3) ∧ deriv a 0 ≠ 0

/-- Germ comparison at a common point with no tangent matching assumption. -/
abbrev Same_Stmt : Prop :=
  ∀ a b, Germ a → Germ b → a 0 = b 0 → ArcMove a b

end Frontier.RudolphAmbientArc
end
