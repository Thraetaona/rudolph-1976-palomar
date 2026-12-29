module

public import Frontier.RudolphCount8.Proofs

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
namespace Frontier.RudolphWeight8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphTrace8A Frontier.RudolphTrace8B Frontier.RudolphXHodge
  Frontier.RudolphOriented Frontier.RudolphCircle
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Frontier.RudolphStar8 Frontier.RudolphWeigh8
variable {ι : Type} [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}

open Frontier.RudolphTile8 Frontier.RudolphTrace8Permutation
open scoped Real

open Frontier.RudolphCount8

def Weighted (d : C₂ X) (w : C(X,X)) (A B u : Equiv.Perm ι) (p n : ι → Tri X) :=
  Nonempty (Stars A B p) ∧ Both A B p n ∧ Commute A u ∧ Commute B u ∧
    (∀ i, w.comp (p i) = p (u.symm i)) ∧
    ∃ m k : ℤ, k ≠ 0 ∧ ∀ z r : closed ℝ X, m • cup z r d = k • cup z r (cycle p n)

abbrev Zero_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (u : Module.End ℝ E), Reads 0 u 0

abbrev Extend_Stmt : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}
    {d : C₂ X} {w : C(X,X)}, Tiling d w A B u p n → Weighted d w A B u p n

abbrev Weight_Stmt : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}
    {d : C₂ X} {w : C(X,X)} {ω : LinearMap.BilinForm ℝ (H1 ℝ X)},
    reads d ω → Reads ω (pull ℝ w) 0 → Weighted d w A B u p n →
    value A u + value B u - value (A*B) u = 0

end Frontier.RudolphWeight8
end
