module

public import Frontier.RudolphSmoothDivision.Proofs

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

namespace Frontier.RudolphSmoothNewton

/-- Normalize the first compact Newton edge. Coefficients identically zero
do not participate, and the substitution identity includes x = 0. -/
abbrev Weight_Stmt : Prop :=
  ∀ (m : ℕ) (a : ℕ → ℂ → ℂ), (∀ i < m, AnalyticAt ℂ (a i) 0 ∧ a i 0 = 0) →
    (∃ i < m, ¬ ∀ᶠ t in 𝓝 (0:ℂ), a i t = 0) →
    ∃ (d q : ℕ) (b : ℕ → ℂ → ℂ), 0 < d ∧ 0 < q ∧
      (∃ i < m, b i 0 ≠ 0) ∧
      ∀ i < m, AnalyticAt ℂ (b i) 0 ∧
        ((∀ᶠ t in 𝓝 (0:ℂ), a i t = 0) → b i 0 = 0) ∧
        ∀ᶠ t in 𝓝 (0:ℂ), a i (t^d) * (t^q)^i = t^(q*m) * b i t

/-- The centered exceptional polynomial cannot be a pure translated power. -/
abbrev Root_Stmt : Prop :=
  ∀ (m : ℕ) (a : ℕ → ℂ) (u : ℂ), 1 < m → a 1 = 0 → u ≠ 0 →
    (∃ i < m, a i ≠ 0) →
    ∃ (c : ℂ) (j : ℕ), 0 < j ∧ j < m ∧
      analyticOrderAt (fun y => (∑ i ∈ Finset.range m, a i * (c+y)^i) + (c+y)^m * u) 0 = j

end Frontier.RudolphSmoothNewton
end
