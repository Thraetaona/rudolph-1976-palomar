module

public import Frontier.RudolphHandle4Tube.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Bond

open Frontier.RudolphHandle4Rim Frontier.RudolphBookSatellite Frontier.RudolphBookTrace
  Frontier.RudolphSmoothBranch Frontier.RudolphBookNest Frontier.RudolphSignedBook
  Frontier.RudolphBookSum Filter Topology
variable {X : Type} [TopologicalSpace X] {n p q : ℕ}

/-- A marked shell with each of its actual outer longitudes null in the
corresponding phase fiber. -/
def Bond (C : Book ↥(shell p q)) (D : Book X) (n : ℕ) :=
  ∃ e : C(↥(shell p q),X), Function.Injective e ∧ ∃ c : Circle,
    (∀ x, D.phase (e x) = c * C.phase x ^ n) ∧
    (∀ t x, D.flow.go (t,e x) = e (C.flow.go (t/n,x))) ∧
    ∀ v : ℝ, ∃ r : C(Circle,↥(D.phase ⁻¹' {c * cis v ^ n})),
      Null r ∧ ∀ x, ∃ y, y.val = spin p q v (x,4) ∧ (r x).val = e y

def Strong (D : Book X) (ts : List Stage) (b : ℝ) :=
  ∀ (xs : List Stage) (t : Stage) (ys : List Stage), ts = xs ++ t::ys →
    ∃ C, Pattern t.p t.q (velocity ys b) C ∧ Bond C D t.after

abbrev Insert_Stmt : Prop :=
  ∀ {T}, Ready T 4 → ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q →
    ∀ {A}, Marked T 4 (p/q:ℝ) A → ∀ b,
      ∃ D, Marked (cable T p q) (1/4) b D ∧ Includes A D p ∧
        ∃ C, Pattern p q b C ∧ Bond C D 1

abbrev Transfer_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q m n : ℕ}
    {C : Book ↥(shell p q)} {D : Book X} {E : Book Y}, Bond C D m → Includes D E n →
    Bond C E (n*m)

abbrev Sources_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ W A, Sources G ρ W A ∧
      ∀ j, Strong (A j) (G.rep (idx j)).ts 0

end Frontier.RudolphHandle4Bond
end
