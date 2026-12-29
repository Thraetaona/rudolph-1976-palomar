module

public import Frontier.RudolphCrossing.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphPageDual
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCoverRank Frontier.RudolphCrossing Frontier.RudolphCircle
  Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase
noncomputable section

variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
  {A K : Set X} {p : Y → X} {h : Y → ℝ} {F : Motion ↥A}


def inside (p : Y → X) (K A : Set X) : Set ↥(p ⁻¹' K) := {y | p y.val ∈ A}

def sub (p : Y → X) (le : A ⊆ K) : C(↥(p ⁻¹' A),↥(p ⁻¹' K)) :=
  ⟨fun y => ⟨y.val,le y.property⟩,by fun_prop⟩

def restriction (k : Type) [Field k] (le : A ⊆ K) (L : Lines F p h) (t : ℝ) :=
  pull k ((sub p le).comp (slice L t))

/-- No duality, basis or nonsingularity needed for isotropy.
The stronger conclusion uses only cap injectivity in degree three. -/
abbrev Page_Stmt : Prop :=
  ∀ (k : Type) [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A K : Set X} {p : Y → X} {h : Y → ℝ} {F : Motion ↥A}
    (le : A ⊆ K) (L : Lines F p h), Continuous h →
    let H := fun y : ↥(p ⁻¹' K) => h y.val
    ∀ (c : C₂ ↥(level p A h)), boundary2 c = 0 →
      ∃ ω : LinearMap.BilinForm k (H1 k ↥(level p A h)),
        (∀ z w, ω (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) = cup z w c) ∧
        (∀ x y, ω x y = -ω y x) ∧ ((2 : k) ≠ 0 → ω.IsAlt) ∧
        ∀ D, Filling L (sub p le) H c D → ∀ t,
          let P := LinearMap.range (restriction k le L t)
          P ≤ ω.orthogonal P ∧
          (Detects k (inside p K A) H → Injects k (inside p K A) H D → ω.orthogonal P = P)

end
end Frontier.RudolphPageDual
