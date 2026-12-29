module

public import Frontier.Portfolio08Simplex.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.Portfolio08Double
open Canon Frontier.Portfolio07Link Frontier.Portfolio08Simplex Frontier.Portfolio08Kernel

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Double (p : C(Y,X)) (s : C(Y,Y)) : Prop where
  cover : IsCoveringMap p
  onto : Function.Surjective p
  invol : Function.Involutive s
  free : ∀ y, s y ≠ y
  proj : ∀ y, p (s y) = p y
  fiber : ∀ y z, p y = p z → z = y ∨ z = s y

def Halves (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ c : Cn Y 2, (D Y).boundary 1 c = 0 →
    ∃ z : Cn Y 2, (D Y).boundary 1 z = 0 ∧
      ∃ w, c = (2:ℤ) • z + (D Y).boundary 2 w

/-- No finiteness, compactness, smoothness or orientation hypotheses. -/
abbrev Halves_Stmt : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(Y,X)) (s : C(Y,Y)), Double p s → Base X → Halves Y

/-- A uniform odd annihilator of H₂ and the vanishing of the actual
rational singular homology, in exactly the convention of the filling theorem. -/
abbrev Middle_Stmt : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (d : ℕ) [NeZero d], IsTopologicalManifoldWithBoundary d Y → Halves Y →
    (∃ r : ℤ, Odd r ∧ ∀ c : Cn Y 2, (D Y).boundary 1 c = 0 →
      ∃ w, (D Y).boundary 2 w = r • c) ∧ Middle Y

end Frontier.Portfolio08Double
