module

public import Frontier.RudolphSurface6JActual.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6KPath

open Frontier.RudolphCircle Frontier.RudolphPhase Frontier.RudolphBookAnnuli
  Frontier.RudolphBookLoops
variable {Y : Type} [TopologicalSpace Y] {y : Y}

def chord (f : C(ℝ,Y)) (u v : ℝ) : Edge Y :=
  ⟨fun t => f (u + t*(v-u)),by fun_prop⟩

def step (f : C(ℝ,Y)) (j : ℕ) := chord f j (j+1:ℝ)

def route (a : ∀ x : Y, Path y x) (f : C(ℝ,Y)) (n : ℕ) :=
  ((List.range n).map (fun j => label a (step f j))).sum

def orient {Q : Type} [AddGroup Q] (s : Bool) (x : Q) := if s then x else -x

abbrev Chop_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {y : Y} (a : ∀ x : Y, Path y x)
    (f : C(ℝ,Y)) (n : ℕ), label a (chord f 0 n) = route a f n ∧
      label a (chord f n 0) = -route a f n

/-- The starting point of the circular parametrization may rotate during
the deformation. Only the seam access path is changed. -/
abbrev Rotate_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {y : Y} (a : ∀ x : Y, Path y x)
    (g : C(Circle,Y)) (H : C(Circle × I,Y)),
    (∀ z, H (z,0) = g z) → ∀ (s : Bool) (b : ℝ) {n : ℕ}, 0 < n →
    ∀ f : C(ℝ,Y), (∀ u, f u = H (longitude s (cis (b + u/n)),1)) →
      ∃ d : Path y (g 1), cls ((d.trans (turn.map g.continuous)).trans d.symm) =
        orient s (route a f n)

end Frontier.RudolphSurface6KPath
end

