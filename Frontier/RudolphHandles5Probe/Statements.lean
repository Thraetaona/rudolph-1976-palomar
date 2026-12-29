module

public import Frontier.RudolphHandles5Branch.Proofs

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

namespace Frontier.RudolphHandles5Probe

open Frontier.RudolphHandles5Branch

/-- Integer increments for one marked column and one marked row. -/
def slope (p B b : ℕ) : ℤ :=
  (if b ≤ B then (p:ℤ) else 0) - (↑B + 1)

def track (p q : ℕ) (a : Circle) (b c : ℕ) (t : I) :=
  spin p q ((q*b+p*c:ℕ):ℝ) (arc p q a t)

def rim (p q : ℕ) (x : layer p q) :=
  ‖x.val.val.2‖ = 4 ∨ ‖value p q x.val.val‖ = 1/4

abbrev Slope_Stmt : Prop :=
  ∀ {p : ℕ} (B : Fin (p-1)), ∃ f : Fin p → ℤ,
    ∀ b : Fin p, ∀ b' : Fin p, b'.val = (b.val+1)%p →
    f b - f b' = slope p B b

/-- The probe is *constant* on both the binding and the companion rims.
It is defined even on the interpolated flow collar. -/
abbrev Probe_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q → ∀ a : Circle, (a:ℂ)^q = -1 →
    ∀ (B : Fin (p-1)) (C : Fin (q-1)),
    ∃ F : C(layer p q,Circle), (∀ x, rim p q x → F x = 1) ∧
      ∀ (b : Fin p) (c : Fin (q-1)), ∃ u : Edge ℝ,
        u 1 - u 0 = (if c = C then (slope p B b : ℝ) else 0) ∧
        ∀ t, ∀ y : layer p q, y.val.val = track p q a b c t → F y = cis (u t)

end Frontier.RudolphHandles5Probe
end
