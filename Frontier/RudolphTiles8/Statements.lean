module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Mathlib.Analysis.Complex.CoveringMap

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

namespace Frontier.RudolphTiles8

def level (p q : ℕ) (u : Circle) : Set Point :=
  {x | x ∈ body p q ∧ direction (value p q x) = u}

def zone (p : ℕ) : Set ℂ := {v | ‖v‖ ≤ 4^p ∧ 1/2 ≤ ‖v-1‖}

def proj (p q : ℕ) (x : Point) : ℂ := x.2 ^ p / (x.1 : ℂ) ^ q

abbrev Orbit_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q →
    (∀ t x, proj p q (spin p q t x) = proj p q x) ∧
    (∀ (z : Circle) (d : ℂ), ‖d‖ ≤ 1/2 →
      proj p q (normal p q (z,d)) = 1 + d / (z:ℂ)^(p*q)) ∧
    (∀ (z a : Circle), proj p q (z,4*(a:ℂ)) = 4^p * (a:ℂ)^p / (z:ℂ)^q)

abbrev Cover_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ u : Circle,
    ∃ F : C(↥(level p q u),↥(zone p)),
      (∀ x, (F x).val = proj p q x.val) ∧ Function.Surjective F ∧
      IsOpenMap F ∧ (∀ v, (F ⁻¹' {v}).Finite) ∧
      IsCoveringMapOn F {v | v.val ≠ 0}

end Frontier.RudolphTiles8
end
