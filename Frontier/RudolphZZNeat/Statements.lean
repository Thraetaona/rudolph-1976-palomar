module

public import Frontier.RudolphSmooth.Statements
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZZNeat
open Frontier.RudolphSmooth Set Filter Complex
open scoped Topology ContDiff NNReal
noncomputable section

/-- Adjust the embedding by a radial contraction whose coefficient is
one on the circle and has positive radial derivative there. -/
def push (d : Loop) (ε : ℝ) (z : ℂ) := (1 + ε * (normSq z - 1)) • d z

def outward (d : Loop) (z : ℂ) := fderiv ℝ (radiusSq ∘ d) z z

def Neat (k d : Loop) : Prop := Disk k d ∧ ∀ z ∈ circle1, 0 < outward d z

abbrev Gain_Stmt : Prop :=
  ∀ k d, Disk k d → ∀ z ∈ circle1,
    0 ≤ outward d z ∧ ∀ ε : ℝ, outward (push d ε) z = outward d z + 4 * ε

/-- A whole interval of embedded disks fixing the original boundary
parametrization pointwise, transverse for every positive time. -/
abbrev Family_Stmt : Prop :=
  ∀ k d, Disk k d → ∃ δ : ℝ, 0 < δ ∧ push d 0 = d ∧
    ∀ ε ∈ Icc (0 : ℝ) δ, Disk k (push d ε) ∧ EqOn (push d ε) d circle1 ∧
      (0 < ε → Neat k (push d ε))

abbrev Neat_Stmt : Prop :=
  ∀ k d, Disk k d → ∃ d' : Loop, Neat k d' ∧ ∀ z ∈ circle1, d' z = d z

end
end Frontier.RudolphZZNeat
