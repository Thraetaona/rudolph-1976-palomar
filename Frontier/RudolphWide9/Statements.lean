module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphJoined8.Proofs
public import Frontier.RudolphLive8.Proofs
public import Frontier.RudolphTiles8Rims.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
open Set Complex Filter Topology
open Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow
open scoped Classical

namespace Frontier.RudolphWide9

open Frontier.RudolphTiles8 Frontier.RudolphTiles8Rims Frontier.RudolphBookAnnuli
  Frontier.RudolphCaps5Arcs Frontier.RudolphBookSatellite
open scoped ComplexConjugate

def extent (s : ℂ) : ℝ := (1/4)/‖s‖

def rigid (R : ℝ) (p q : ℕ) := solid R ∩ {x | 1/2 ≤ ‖value p q x‖}
def layer (R : ℝ) (p q : ℕ) := solid R ∩ {x | 1/4 ≤ ‖value p q x‖}

def sheet (R : ℝ) (p q : ℕ) (u : Circle) : Set Point :=
  {x | x ∈ rigid R p q ∧ direction (value p q x) = u}

def region (R : ℝ) (p : ℕ) : Set ℂ := {v | ‖v‖ ≤ R^p ∧ 1/2 ≤ ‖v-1‖}

abbrev Cover_Stmt : Prop :=
  ∀ {R : ℝ}, 0 ≤ R → ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (u : Circle) (σ : Bool),
    ∃ F : C(↥(sheet R p q u),↥(region R p)),
      (∀ x, (F x).val = view σ (proj p q x.val)) ∧ Function.Surjective F ∧
      IsOpenMap F ∧ (∀ v, (F ⁻¹' {v}).Finite) ∧
      IsCoveringMapOn F {v | v.val ≠ 0}

abbrev Seam_Stmt : Prop :=
  ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ ≤ 1/4 → ∀ {p q : ℕ}, 0 < p → 0 < q →
    ∀ (T : Chart) (r : ℕ) (σ : Bool) (a : Circle) (t : ℝ),
      let R := extent s
      let x := (longitude σ (cis (winding r true * t)),(R:ℂ)*(a:ℂ))
      4 ≤ R ∧ x ∈ rigid R p q ∧
      resize T s x = T (x.1,(1/4:ℂ)*((direction s * a : Circle):ℂ)) ∧
      (view σ (proj p q x))⁻¹ = (cis t:ℂ)^(r*q) / view σ ((R:ℂ)^p * (a:ℂ)^p)

end Frontier.RudolphWide9
end
