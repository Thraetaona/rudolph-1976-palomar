module

public import Frontier.RudolphSignedBook.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate

open Frontier.RudolphSignedBook
namespace Frontier.RudolphBookScale

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A physical inclusion with phase up to a single fixed rotation, retaining
the time law on the whole included piece. -/
def Includes (A : Book X) (B : Book Y) (n : ℕ) : Prop :=
  ∃ i : C(X,Y), Function.Injective i ∧ ∃ c : Circle,
    (∀ x, B.phase (i x) = c * A.phase x ^ n) ∧
    ∀ t x, B.flow.go (t,i x) = i (A.flow.go (t/n,x))

abbrev Compose_Stmt : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Book X} {B : Book Y} {C : Book Z} {m n : ℕ},
    Includes A B m → Includes B C n → Includes A C (n*m)

abbrev Resize_Stmt : Prop :=
  ∀ {T r}, Ready T r → ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ ≤ r →
    ∀ {b A}, Marked T r b A →
      ∃ B, Marked (resize T s) 4 b B ∧ Includes A B 1

abbrev Insert_Stmt : Prop :=
  ∀ {T}, Ready T 4 → ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q →
    ∀ {A}, Marked T 4 (p/q:ℝ) A → ∀ b,
      ∃ D, Marked (cable T p q) (1/4) b D ∧ Includes A D p ∧
        ∃ C, Pattern p q b C ∧ Includes C D 1

end Frontier.RudolphBookScale
end
