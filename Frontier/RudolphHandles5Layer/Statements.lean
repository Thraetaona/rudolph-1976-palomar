module

public import Frontier.RudolphHandles5Cover.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Layer

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled
open Frontier.RudolphHandles5Cover Frontier.RudolphTrace

variable {p q : ℕ}

def turnShell (p q : ℕ) (v : ℝ) (x : ↥(shell p q)) : Point :=
  spin p q v x.val

abbrev Rotate_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (v : ℝ),
    ∃ g : ↥(shell p q) ≃ₜ ↥(shell p q), ∀ x, (g x).val = turnShell p q v x ∧
      direction (value p q (g x).val) = cis v * direction (value p q x.val) ∧
      (Core (g x) ↔ Core x)

/-- Restrict a full marked shell to one phase layer in the cyclic page.
Interior points remain interior because all *other* phase choices form
a closed set, disjoint from the prescribed phase. -/
abbrev Layer_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {n p q : ℕ}, 0 < n → 0 < p → 0 < q →
    ∀ {D : Book X} {C : Book ↥(shell p q)} {b : ℝ}, Pattern p q b C →
    ∀ {e : C(↥(shell p q),X)}, Function.Injective e → Clear e ∅ →
    ∀ {c : Circle}, (∀ x, D.phase (e x) = c * C.phase x ^ n) →
    ∀ (J : Y ≃ₜ ↥(D.phase ⁻¹' {1})) (v : ℝ), cis v ^ n = c⁻¹ →
    ∃ ι : C(layer p q,Y), Function.Injective ι ∧
      (∀ x, ¬RudolphHandles5Probe.rim p q x → ι x ∈ interior (range ι)) ∧
      ∀ x, ∃ u : ↥(shell p q), u.val = spin p q v x.val.val ∧
        (J (ι x)).val = e u ∧ C.phase u = cis v

end Frontier.RudolphHandles5Layer
end
