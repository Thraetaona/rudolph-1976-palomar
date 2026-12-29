module

public import Frontier.RudolphFlux.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphIncidence
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphCochainEnds Frontier.RudolphStep Frontier.RudolphCoverRank Frontier.RudolphActualPair Frontier.RudolphStokes Frontier.RudolphCrossing Frontier.RudolphFlux FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k] {A : Set X}
    {H : X → ℝ} {j : C(Y,X)} {g : ℕ} {a b : Fin g → Edge Y}

/-- The first test takes values on a positively oriented symplectic pair.
The loops on different handles need not share a base point. -/
def Normal (A : Set X) (H : X → ℝ) (k : Type) [Field k] (j : C(Y,X))
    (a b : Fin g → Edge Y) : Prop :=
  ∃ J : Kernel k A H, ∀ i,
    J.trace (j.comp (a i)) ∈ allowed k A ∧ J.trace (j.comp (b i)) ∈ allowed k A ∧
    ∀ l, J.trace (j.comp (a i)) (j.comp (a l)) = 0 ∧
      J.trace (j.comp (a i)) (j.comp (b l)) = (if i = l then 1 else 0) ∧
      J.trace (j.comp (b i)) (j.comp (a l)) = (if i = l then -1 else 0) ∧
      J.trace (j.comp (b i)) (j.comp (b l)) = 0

def expands (a b : Fin g → Edge Y) (ω : LinearMap.BilinForm k (H1 k Y)) : Prop :=
  ∀ z w : closed k Y, ω (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) =
    ∑ i, (z.val (a i) * w.val (b i) - z.val (b i) * w.val (a i))

def detects (k : Type) [Field k] (a b : Fin g → Edge Y) : Prop :=
  ∀ z : closed k Y, (∀ i, z.val (a i) = 0) → (∀ i, z.val (b i) = 0) → z ∈ coboundary k Y

abbrev Bound_Stmt : Prop :=
  ∀ {X k : Type} [TopologicalSpace X] [Field k] (c : Chains k (Edge X)),
    (∀ z : closed k X, integrate z.val c = 0) → bounds c

/-- Reverse inclusion from a mixed intersection cochain. This only uses
its incidence numbers on a generating list on the actual page. -/
abbrev Reverse_Stmt : Prop :=
  ∀ {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k] {A : Set X}
    {H : X → ℝ} {j : C(Y,X)} {g : ℕ} {a b : Fin g → Edge Y},
    Continuous H → Detects k A H → (∀ y, j y ∈ A) → Normal A H k j a b →
    detects k a b → ∀ ω : LinearMap.BilinForm k (H1 k Y), expands a b ω →
    let P := LinearMap.range (induced k j)
    ω.orthogonal P ≤ P

end
end Frontier.RudolphIncidence
