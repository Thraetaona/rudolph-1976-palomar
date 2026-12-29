module

public import Frontier.RudolphSmoothPuiseux.Proofs
public import Frontier.RudolphSmooth.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth
open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify
open Frontier.RudolphFinish Frontier.RudolphTrace

namespace Frontier.RudolphSmoothProfile

abbrev Row := ℕ × ℕ × ℕ

/-- Copy count, winding, positive slope magnitude. -/
def row (t : Stage) : Row := (t.after,t.p,t.q)
def spine (ts : List Stage) : Profile := (ts.map row).toFinset

structure Levels (s : Profile) : Prop where
  outside : ∃ t ∈ s, t.1 = 1
  size : ∀ t ∈ s, 0 < t.1 ∧ 2 ≤ t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.1.Coprime t.2.2
  unique : ∀ t ∈ s, ∀ u ∈ s, t.1 = u.1 → t = u
  next : ∀ t ∈ s, t.1 ≠ 1 →
    ∃ u ∈ s, t.1 = u.1 * u.2.1 ∧ u.2.1 * (t.2.1 * t.2.2) < u.2.2 ∧
      ∀ w ∈ s, w.1 < t.1 → w.1 ≤ u.1

abbrev Profile_Stmt : Prop :=
  ∀ m a ts, Tower m a ts → ts ≠ [] →
    Levels (spine ts) ∧ instructions (spine ts) = RudolphSmoothDetour.code ts

/-- The parameters producing the measured stages describe the actual braid
at every admissible radius and with either sign. -/
structure Representative (k : Loop) where
  m : ℕ
  a : ℕ → ℂ
  y : ℂ → ℂ
  r : ℝ
  ts : List Stage
  normalized : Normalized m a y r
  tower : Tower m a ts
  measured : Measured m a [] ts
  nonempty : ts ≠ []
  model : Model k (RudolphSmoothDetour.code ts)
  small : ∀ᶠ ρ in 𝓝[>] (0:ℝ), RudolphSmoothBraids.Good y r ρ
  isotopy : ∀ ρ, RudolphSmoothBraids.Good y r ρ →
    let b := RudolphSmoothBraids.braid m y ρ
    Knot b ∧ Isotopic k b ∧ Knot (inverse b) ∧ Isotopic (inverse k) (inverse b)

abbrev Braid_Stmt : Prop :=
  ∀ k, Algebraic k → ¬ Isotopic k standard → Nonempty (Representative k)

end Frontier.RudolphSmoothProfile
end
