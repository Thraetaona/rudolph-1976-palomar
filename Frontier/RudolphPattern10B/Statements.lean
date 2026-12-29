module

public import Frontier.RudolphPattern10A.Proofs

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

namespace Frontier.RudolphPattern10B
open Frontier.RudolphPattern10A

def nearShift (p q : ℕ) (σ : Bool) (t : ℝ) : Circle :=
  (longitude σ (cis (t/((p*q:ℕ):ℝ))))⁻¹

def farShift (q : ℕ) (σ : Bool) (t : ℝ) : Circle :=
  longitude σ (cis (t/q))

abbrev Motion_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (R : ℝ) (σ : Bool) (t : ℝ) (u b z : Circle),
    (∀ x ∈ sheet R p q u, spin p q t x ∈ sheet R p q (cis t * u) ∧
      view σ (proj p q (spin p q t x)) = view σ (proj p q x)) ∧
    (b^p = u → (cis (t/p) * b)^p = cis t * u) ∧
    spin p q t (near p q σ u z) = near p q σ (cis t * u) (nearShift p q σ t * z) ∧
    spin p q t (far R σ b z) = far R σ (cis (t/p)*b) (farShift q σ t * z) ∧
    ∀ w : ℂ,
      1 + small σ (cis t*u) * ((nearShift p q σ t:ℂ)*w)^(p*q) =
        1 + small σ u * w^(p*q) ∧
      big R p σ (cis (t/p)*b) * ((farShift q σ t:ℂ)*w)^q =
        big R p σ b * w^q

abbrev Times_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (n : ℕ), 0 < n →
    ∀ (σ : Bool) (t : ℝ) (d : ℝ),
      nearShift p q σ (t/n) = (cis ((t/n)*rate p q d σ outerRim))⁻¹ ∧
      farShift q σ (t/n) = longitude σ (cis ((t/(n*p:ℝ))*(p/q:ℝ))) ∧
      cis ((t/n)/p) = cis (t/(n*p:ℝ))

end Frontier.RudolphPattern10B
end
