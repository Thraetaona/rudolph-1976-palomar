module

public import Frontier.RudolphDual4Gauge.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Coordinates
open Canon Frontier.RudolphSingular Frontier.RudolphStokes
open scoped unitInterval
noncomputable section

structure Coordinates where
  one : I ≃ₜ ClosedSimplex 1
  two : Δ2 ≃ₜ ClosedSimplex 2
  three : Δ3 ≃ₜ ClosedSimplex 3
  four : C(Δ4,ClosedSimplex 4)

variable (c : Coordinates) {X : Type} [TopologicalSpace X]

def r1 (a : SingularSimplex X 1) : Edge X := a.comp ⟨c.one,c.one.continuous⟩
def r2 (a : SingularSimplex X 2) : Tri X := a.comp ⟨c.two,c.two.continuous⟩
def r3 (a : SingularSimplex X 3) : Tet X := a.comp ⟨c.three,c.three.continuous⟩
def r4 (a : SingularSimplex X 4) : Four X := a.comp c.four

structure Matches (c : Coordinates) : Prop where
  edge : ∀ {X : Type} [TopologicalSpace X] (a : SingularSimplex X 2),
    r1 c (a.face 0) = e12 (r2 c a) ∧ r1 c (a.face 1) = e02 (r2 c a) ∧ r1 c (a.face 2) = e01 (r2 c a)
  tri : ∀ {X : Type} [TopologicalSpace X] (a : SingularSimplex X 3),
    r2 c (a.face 0) = f0 (r3 c a) ∧ r2 c (a.face 1) = f1 (r3 c a) ∧
    r2 c (a.face 2) = f2 (r3 c a) ∧ r2 c (a.face 3) = f3 (r3 c a)
  tet : ∀ {X : Type} [TopologicalSpace X] (a : SingularSimplex X 4),
    r3 c (a.face 0) = d0 (r4 c a) ∧ r3 c (a.face 1) = d1 (r4 c a) ∧
    r3 c (a.face 2) = d2 (r4 c a) ∧ r3 c (a.face 3) = d3 (r4 c a) ∧ r3 c (a.face 4) = d4 (r4 c a)
  initial : ∀ {X : Type} [TopologicalSpace X] (a : SingularSimplex X 4),
    r2 c (a.comp (affineSimplex (simplexVertex ∘ frontIndex (show 2 ≤ 4 by decide)))) =
      f3 (d4 (r4 c a))
  final : ∀ {X : Type} [TopologicalSpace X] (a : SingularSimplex X 4),
    r2 c (a.comp (affineSimplex (simplexVertex ∘ backIndex (show 2 + 2 = 4 from rfl)))) =
      f0 (d0 (r4 c a))

abbrev Coordinates_Stmt : Prop := ∃ c, Matches c

end
end Frontier.RudolphDual4Coordinates
