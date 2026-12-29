module

public import Frontier.RudolphTile8.Proofs
public import Frontier.RudolphTrace8Permutation.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphCount8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphTrace8A Frontier.RudolphTrace8B Frontier.RudolphXHodge
  Frontier.RudolphOriented Frontier.RudolphCircle
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Frontier.RudolphStar8 Frontier.RudolphWeigh8
variable {ι : Type} [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}

open Frontier.RudolphTile8 Frontier.RudolphTrace8Permutation
open scoped Real

abbrev Count_Stmt : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}
    {d : C₂ X} {w : C(X,X)} {ω : LinearMap.BilinForm ℝ (H1 ℝ X)},
    reads d ω → Reads ω (pull ℝ w) 0 → Tiling d w A B u p n →
    value A u + value B u - value (A*B) u = 0

def Angle (x y : ℝ) := ∃ k : ℤ, x = y + k

abbrev Angle_Stmt : Prop :=
  ∀ {x y : ℝ}, Angle x y → Real.cot (π*x) = Real.cot (π*y)

abbrev Reverse_Stmt : Prop :=
  ∀ x : ℝ, Real.cot (π*(-x)) = -Real.cot (π*x)

end Frontier.RudolphCount8
end
