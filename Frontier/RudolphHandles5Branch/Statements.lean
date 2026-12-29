module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs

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

namespace Frontier.RudolphHandles5Branch

open Complex

/-- Label the roots in their actual order under the transverse rotation. -/
def rotor (p q b : ℕ) := cis ((q:ℝ)*b/p)
def vertex (p q : ℕ) (a : Circle) (c : ℕ) := rotor q p c * a
abbrev layer (p q : ℕ) := {x : ↥(shell p q) // direction (value p q x.val) = 1}

def sheet (p q b : ℕ) (w : ℂ) : Prop :=
  w = (rotor p q b : ℂ) * ((w^p)^((p:ℂ)⁻¹))

abbrev Rotor_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → p.Coprime q →
    Function.Injective (fun b : Fin p => rotor p q b) ∧
    ∀ z : Circle, z ^ p = 1 ↔ ∃ b : Fin p, rotor p q b = z

/-- Integer data at branch vertices give a circle map on the whole phase
layer, including the negative real ray and the origin of the radical. -/
abbrev Sector_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → p.Coprime q →
    ∀ (f : Fin p → ℤ) (H : C(Circle,ℝ)),
    (∀ x : Circle, (x:ℂ)^q = -1 → ∃ m : ℤ, H x = m) →
    ∃ F : C(layer p q,Circle), ∀ x b, sheet p q (b : Fin p) x.val.val.2 →
      F x = cis ((f b : ℝ) * (cutoff x.val.val.2 * H x.val.val.1))

end Frontier.RudolphHandles5Branch
end
