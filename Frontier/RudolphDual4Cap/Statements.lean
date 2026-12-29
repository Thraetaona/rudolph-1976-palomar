module

public import Frontier.RudolphDual4Tails.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Cap
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphStokes
  Frontier.RudolphFlux Frontier.RudolphCyclicRank Frontier.RudolphStep
  Frontier.RudolphDual4Tails Frontier.RudolphDual4Rank Frontier.RudolphActualPair
  Frontier.RudolphCochainCover Frontier.RudolphCochainEnds
noncomputable section
variable {k X : Type} [Field k] [TopologicalSpace X]

def differential (v : Tet X → k) (d : Four X) :=
  v (d0 d) - v (d1 d) + v (d2 d) - v (d3 d) + v (d4 d)

/-- Alexander–Whitney product in bidegree (2,2). -/
def product (b z : Tri X → k) (d : Four X) := b (f3 (d4 d)) * z (f0 (d0 d))

def Relative (A : Set X) {D : Type} [TopologicalSpace D] (v : C(D,X) → k) : Prop :=
  ∀ a, (∀ u, a u ∈ A) → v a = 0

/-- A fundamental chain integrating cochains with finite support on each
orbit. Only the values on such cochains enter the two laws. The second law
is surjectivity of absolute degree-two cap product onto relative two-cycles,
tested on all relative two-cocycles. -/
structure Caps (k : Type) [Field k] (A : Set X) (t : ℤ → C(X,X))
    (L : (Four X → k) →ₗ[k] k) : Prop where
  stokes : ∀ v : Tet X → k, Short t v → Relative A v → L (differential v) = 0
  onto : ∀ c, rel2 k A c = 0 → ∃ b : Tri X → k, Short t b ∧ (∀ d, delta b d = 0) ∧
    ∀ z : co k A Δ2, cob k A z = 0 → z c = L (product b (fun a => z (gen k A a)))

abbrev Reduce_Stmt : Prop :=
  ∀ {k X : Type} [Field k] [TopologicalSpace X] {A : Set X}
    {t : ℤ → C(X,X)} {h : X → ℝ} {L : (Four X → k) →ₗ[k] k},
    Shifts t → Level t h → Module.Finite k (RudolphCyclicRank.H2 k X) → Caps k A t L →
    ∀ w : allowed k A, (∀ z : closed k X, L (product (jump h z.val) (dg w.val)) = 0) →
      ∃ z : closed k X, RudolphPageH1.pre k (RudolphSmall.incl A) z = edge k A w

abbrev Rank_Stmt : Prop :=
  ∀ {k X : Type} [Field k] [TopologicalSpace X] {A : Set X}
    {t : ℤ → C(X,X)} {h : X → ℝ} {L : (Four X → k) →ₗ[k] k},
    Shifts t → Level t h → Module.Finite k (RudolphCyclicRank.H2 k X) → Module.Finite k (H1 k ↥A) →
    Caps k A t L → Enough k (RudolphSmall.incl A)

end
end Frontier.RudolphDual4Cap
