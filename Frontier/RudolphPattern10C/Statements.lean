module

public import Frontier.RudolphPattern10B.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
  Frontier.RudolphTiles8 Frontier.RudolphTiles8Rims Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphBookSatellite Frontier.RudolphWide9
open scoped Classical ComplexConjugate

namespace Frontier.RudolphPattern10C
open Frontier.RudolphPattern10A
open Frontier.RudolphPattern10B Frontier.RudolphBookBasis Frontier.RudolphSmooth
open Frontier.RudolphCaps5Glue

def width : ℝ := Real.sqrt (15/16)

def start (σ : Bool) (b : Circle) (z : Disc) : E :=
  ((width:ℂ) * view σ z.val, (Real.sqrt (1 - (width * ‖z.val‖)^2):ℂ) * (b:ℂ))

abbrev Initial_Stmt : Prop :=
  ∀ σ : Bool,
    (∃ e : (Circle × Disc) ≃ₜ ↥(outside initial (1/4)),
      (∀ b z, (e (b,z)).val = start σ b z) ∧
      (∀ x, (e.symm x).1 = direction x.val.2 ∧
        (e.symm x).2.val = view σ x.val.1 / (width:ℂ))) ∧
    (∀ b z, start σ b (edge z) = initial (longitude σ z,(1/4:ℂ)*(b:ℂ))) ∧
    ∀ b z, start σ b z ∈ outside initial (1/4) ∧ direction (start σ b z).2 = b ∧
      (‖(start σ b z).2‖ = 1/4 ↔ ‖z.val‖ = 1)

abbrev Return_Stmt : Prop :=
  ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ ≤ 1/4 → ∀ {p q : ℕ}, 0 < p → 0 < q →
    ∀ (σ : Bool) (b z : Circle),
      start σ (direction s*b) (edge z) = resize initial s (far (extent s) σ b z) ∧
      ∀ (t : ℝ) (w : Disc), RudolphBookBasis.rotate (p/q:ℝ) (t/p)
          (start σ (direction s*b) w) =
        start σ (direction s*(cis (t/p)*b)) (RudolphCaps5Glue.spin (farShift q σ t) w) ∧
        big (extent s) p σ (cis (t/p)*b) *
            (RudolphCaps5Glue.spin (farShift q σ t) w).val^q =
          big (extent s) p σ b * w.val^q

end Frontier.RudolphPattern10C
end
