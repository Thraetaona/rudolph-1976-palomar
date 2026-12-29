module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphJoined8.Proofs
public import Frontier.RudolphLive8.Proofs
public import Frontier.RudolphUnion9.Proofs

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

namespace Frontier.RudolphPattern10A

abbrev Roots (p : ℕ) (u : Circle) := {b : Circle // b^p = u}

def near (p q : ℕ) (σ : Bool) (u z : Circle) := location p q σ u z⁻¹ outerRim
def far (R : ℝ) (σ : Bool) (b z : Circle) : Point := (longitude σ z,(R:ℂ)*(b:ℂ))
def small (σ : Bool) (u : Circle) : ℂ := view σ ((1/2:ℂ)*(u:ℂ))
def big (R : ℝ) (p : ℕ) (σ : Bool) (b : Circle) : ℂ := (view σ ((R:ℂ)^p*(b:ℂ)^p))⁻¹

abbrev Boundaries_Stmt : Prop :=
  ∀ {R : ℝ}, 4 ≤ R → ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q →
    ∀ (σ : Bool) (u : Circle),
      Finite (Roots p u) ∧ Nonempty (Roots p u) ∧
      Continuous (near p q σ u) ∧ Function.Injective (near p q σ u) ∧
      (∀ z, near p q σ u z ∈ sheet R p q u) ∧
      Continuous (fun x : Circle × Circle => far R σ x.1 x.2) ∧
      Function.Injective (fun x : Circle × Circle => far R σ x.1 x.2) ∧
      (∀ (b : Roots p u) z, far R σ b.val z ∈ sheet R p q u) ∧
      (∀ b z w, near p q σ u z ≠ far R σ b w) ∧
      ∀ x ∈ sheet R p q u,
        (‖view σ (proj p q x) - 1‖ = 1/2 ↔ ∃ z, x = near p q σ u z) ∧
        (‖view σ (proj p q x)‖ = R^p ↔ ∃ (b : Roots p u) (z : Circle), x = far R σ b.val z)

abbrev Values_Stmt : Prop :=
  ∀ {R : ℝ}, 4 ≤ R → ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (σ : Bool) (u b z : Circle),
    ‖small σ u‖ = 1/2 ∧ ‖big R p σ b‖ = (R^p)⁻¹ ∧
    view σ (proj p q (near p q σ u z)) = 1 + small σ u * (z:ℂ)^(p*q) ∧
    (view σ (proj p q (far R σ b z)))⁻¹ = big R p σ b * (z:ℂ)^q

abbrev Resize_Stmt : Prop :=
  ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ ≤ 1/4 → ∀ (T : Chart) (σ : Bool) (b z : Circle),
    resize T s (far (extent s) σ b z) =
      T (longitude σ z,(1/4:ℂ)*((direction s * b : Circle):ℂ))

end Frontier.RudolphPattern10A
end
