module

public import Frontier.RudolphSmoothBraids.Proofs
public import Frontier.RudolphZZZFinish.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology FormalMultilinearSeries Polynomial
open scoped ContDiff Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets

open Frontier.RudolphSmoothDetour
open Frontier.RudolphSmoothBraids Frontier.RudolphFinish Frontier.RudolphTowers
namespace Frontier.RudolphSmoothIdentify

/-- One independent parametrized representative. Its radius, series, stages
and coefficients can be completely different at every occurrence. -/
def Model (k : Loop) (l : List (ℕ × ℕ)) : Prop :=
  ∃ m a y r ts ρ, Normalized m a y r ∧ Tower m a ts ∧ code ts = l ∧
    Good y r ρ ∧ Isotopic k (braid m y ρ)

abbrev Classify_Stmt : Prop :=
  ∃ build : List (ℕ × ℕ) → Loop, ∀ k l, Model k l →
    Knot (build l) ∧ Isotopic k (build l) ∧ (l = [] → Isotopic k standard)

abbrev Names_Stmt : Prop :=
  ∀ {n m N : ℕ} (D : Forest N) (K : Fin n → Loop) (idx : Fin m → Fin n)
    (pos : Fin m → Bool) (e : Fin m ≃ Root D), (∀ j, D.positive (e j).val = pos j) →
    (∀ j, Model (K (idx j)) (instructions (RudolphTrace.profile D (e j).val))) →
    Nonempty (Names D K idx pos)

end Frontier.RudolphSmoothIdentify
end
