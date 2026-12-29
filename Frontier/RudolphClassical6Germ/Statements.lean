module

public import Frontier.RudolphClassical6Ball.Proofs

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

namespace Frontier.RudolphClassical6Germ
open Frontier.RudolphClassical6Ball

def Germ (a : Loop) : Prop :=
  radiusSq (a 0) < 1 ∧ (∀ᶠ z in 𝓝 (0:ℂ), ContDiffAt ℝ ∞ a z) ∧
    Function.Injective (fderiv ℝ a 0)

def Carries (a b : Loop) : Prop :=
  ∃ f g, Relative f g ∧ (f ∘ a) =ᶠ[𝓝 (0:ℂ)] b

abbrev Path_Stmt : Prop :=
  ∀ H : ℝ × ℂ → E,
    (∀ t ∈ Icc (0:ℝ) 1, Germ (fun z => H (t,z)) ∧
      ∀ᶠ p in 𝓝 (t,(0:ℂ)), ContDiffAt ℝ ∞ H p) →
    Carries (fun z => H (0,z)) (fun z => H (1,z))

abbrev Germ_Stmt : Prop := ∀ a b, Germ a → Germ b → Carries a b

abbrev Straight_Stmt : Prop :=
  ∀ k d, Disk k d → ∃ b, Neat k b ∧ EqOn b d circle1 ∧ b =ᶠ[𝓝 (0:ℂ)] standard

end Frontier.RudolphClassical6Germ
end
