module

public import Frontier.RudolphClassical6Orientation.Proofs
public import Frontier.RudolphOrientedLink.Proofs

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

namespace Frontier.RudolphClassical6Shell

def annulus (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

/-- A smooth annular concordance in concentric shells. The inner boundary
has the standard product collar. The outer boundary is transverse and
has the specified oriented parametrization. Only annulus data are used. -/
structure Shell (k a : Loop) (r : ℝ) : Prop where
  range : r ∈ Ioo (0:ℝ) 1
  smooth : SmoothNear (annulus r) a
  inj : InjOn a (annulus r)
  immersion : ∀ z ∈ annulus r, Function.Injective (fderiv ℝ a z)
  lower : ∀ z ∈ annulus r, r < ‖z‖ → r^2 < radiusSq (a z)
  upper : ∀ z ∈ annulus r, ‖z‖ < 1 → radiusSq (a z) < 1
  outer : EqOn a k circle1
  neat : ∀ z ∈ circle1, 0 < outward a z
  collar : ∃ t ∈ Ioo r 1, ∀ z ∈ annulus r, ‖z‖ < t → a z = standard z

def cap (r : ℝ) (a : Loop) : Loop := fun z => if r < ‖z‖ then a z else standard z

def ToUnknot (k : Loop) : Prop := ∃ a r, Shell k a r

abbrev Puncture_Stmt : Prop :=
  ∀ k d, Knot k → Disk k d → ∃ b, Neat k b ∧ EqOn b k circle1 ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), Shell k b r

abbrev Cap_Stmt : Prop :=
  ∀ k a r, Knot k → Shell k a r →
    Neat k (cap r a) ∧ EqOn (cap r a) a (annulus r)

abbrev Disk_Stmt : Prop :=
  ∀ k, Knot k → ((∃ d, Disk k d) ↔ ToUnknot k)

abbrev Transport_Stmt : Prop :=
  ∀ k l, Knot k → Knot l → RudolphAmbientOriented.Ambient k l →
    (ToUnknot k ↔ ToUnknot l)

end Frontier.RudolphClassical6Shell
end
