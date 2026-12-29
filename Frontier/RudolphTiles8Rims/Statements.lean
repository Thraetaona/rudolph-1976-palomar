module

public import Frontier.RudolphTiles8Glue.Proofs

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

open Frontier.RudolphSingular
open scoped unitInterval
open Frontier.RudolphCaps5Arcs Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphTiles8
open scoped ComplexConjugate
namespace Frontier.RudolphTiles8Rims

def view (s : Bool) : ℂ →+* ℂ := if s then RingHom.id ℂ else conj

abbrev Rims_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (r : ℕ) (s : Bool) (a : Circle) (t : ℝ),
    view s (proj p q (location p q s a (cis (winding r false * t)) outerRim)) =
      1 + view s ((1/2:ℂ) * (a:ℂ)) * (cis t:ℂ)^(r*(p*q)) ∧
    (view s (proj p q (longitude s (cis (winding r true * t)),4*(a:ℂ))))⁻¹ =
      (cis t:ℂ)^(r*q) / view s (4^p * (a:ℂ)^p)

abbrev Invariant_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (s : Bool) t x,
    view s (proj p q (spin p q t x)) = view s (proj p q x)

end Frontier.RudolphTiles8Rims
end
