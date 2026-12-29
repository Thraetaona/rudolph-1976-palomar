module

public import Frontier.RudolphHandle4Wind.Proofs
public import Frontier.RudolphAvoid.Proofs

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
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Tube

open Frontier.RudolphCapCycle Frontier.RudolphCircle Frontier.RudolphBookSatellite
  Frontier.RudolphHandle4Rim Frontier.RudolphHandle4Wind FreeAddCommGroup

def half (r : ℝ) : Set Point := solid r ∩ {x | r/2 ≤ ‖x.2‖}

def snap (r : ℝ) (x : Point) : Point := (x.1,(r:ℂ) * direction x.2)

abbrev Tube_Stmt : Prop :=
  ∀ {T : Chart} {r : ℝ}, Tube T r → Vanish ↥(outside T r)

/-- Integral filling on every actual companion page at any phase.
Any subsequent continuous inclusion to the final page takes along this filling. -/
abbrev Fill_Stmt : Prop :=
  ∀ {T : Chart} {r : ℝ}, Tube T r →
    ∀ {b : ℝ} {D : Book ↥(outside T r)}, Marked T r b D →
    ∀ (v : Circle) (a : C(Circle,↥(D.phase ⁻¹' {v}))),
      (∀ z, (a z).val.val = T (z,(r:ℂ)*v)) →
      Null a ∧ ∀ {Y : Type} [TopologicalSpace Y] (i : C(↥(D.phase ⁻¹' {v}),Y)),
        Null (i.comp a)

end Frontier.RudolphHandle4Tube
end
