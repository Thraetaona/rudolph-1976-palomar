module

public import Frontier.RudolphSplice5Shift.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff 
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift
namespace Frontier.RudolphSplice5Unary

def Refit {p : ℕ} (W : Fin p → Chart) (s : ℝ) (k : Loop) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ T, Tube T r ∧ Window s (1/4) r T ∧
    Centered k T ∧ RudolphSplice5Sides.Signed W T r

/-- The operation on just one previously assembled exterior. No second
knot, joint collar, new product or compatibility of signs. -/
def Unary {m : ℕ} (W : Fin m → Chart) : Prop :=
  ∀ (p : ℕ) (j : Fin p → Fin m), Function.Injective j →
    ∀ (s : ℝ), s^2 = 1 → ∀ k, FreeSide s k → SumBook (W ∘ j) k → Refit (W ∘ j) s k

abbrev Paired_Stmt : Prop :=
  ∀ {p q : ℕ} {A : Fin p → Chart} {B : Fin q → Chart} {x y z},
    Splice x y z → Refit A 1 x → Refit B (-1) y → Positioned A B z

abbrev Binary_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart}, (∀ j, Reversible (W j)) →
    Unary W → ∀ Y, Binary W Y

abbrev Actual_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : RudolphSmoothSigned.Diagram K idx pos),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ W A, Sources G ρ W A →
      (∀ j, Reversible (W j)) ∧
      (Unary W → Binary W (occurrence K idx pos))

end Frontier.RudolphSplice5Unary
end
