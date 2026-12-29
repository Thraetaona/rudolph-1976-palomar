module

public import Frontier.RudolphCrossing.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFlux
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphCochainCover Frontier.RudolphCochainEnds Frontier.RudolphStep Frontier.RudolphCoverRank Frontier.RudolphActualPair Frontier.RudolphStokes Frontier.RudolphCrossing FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X k : Type} [TopologicalSpace X] [Field k] {A : Set X} {H : X → ℝ}

def jump (H : X → ℝ) (g : Edge X → k) (a : Tri X) :=
  (step k H (e01 a 1) - step k H (e01 a 0)) * g (e12 a)

def delta (b : Tri X → k) (d : Tet X) := b (f0 d) - b (f1 d) + b (f2 d) - b (f3 d)

def local₂ (b : Tri X → k) : Prop :=
  ∃ L : Set X, IsCompact L ∧ ∀ a : Tri X, (∀ u, a u ∉ L) → b a = 0

/-- A compact absolute two-cocycle prescribing the meridional jump of g
on the boundary forces g to extend as a closed cochain there. -/
abbrev Extend_Stmt : Prop :=
  ∀ {X k : Type} [TopologicalSpace X] [Field k] {A : Set X} {H : X → ℝ},
    Continuous H → Detects k A H → ∀ (g : allowed k A) (b : Tri X → k),
    local₂ b → (∀ d, delta b d = 0) →
    (∀ a : Tri X, (∀ u, a u ∈ A) → b a = jump H g.val a) →
    ∃ z : closed k X, pull (RudolphSmall.incl A) z = edge k A g

/-- Mixed bidegrees (2,2) and (1,3) of an intersection cochain.
Only the boundary response on the specified edges will be normalized. -/
structure Kernel (k : Type) [Field k] (A : Set X) (H : X → ℝ) where
  pair : Tri X → Tri X → k
  lower : Edge X → Tet X → k
  trace : Edge X → Edge X → k
  bounded : ∀ t, local₂ (pair t)
  law : ∀ t d, delta (pair t) d = dg (fun e => lower e d) t
  rel : ∀ e, (∀ u, e u ∈ A) → ∀ d, lower e d = 0
  rim : ∀ t a, (∀ u, a u ∈ A) →
    pair t a = jump H (fun e => dg (fun y => trace y e) t) a

def integrate {S : Type} (v : S → k) : Chains k S →ₗ[k] k := Finsupp.llift _ k k _ v

/-- A finite chain bounding in the interior gives an extension of its
boundary response, without assuming injectivity of the cap product. -/
abbrev Transfer_Stmt : Prop :=
  ∀ {X k : Type} [TopologicalSpace X] [Field k] {A : Set X} {H : X → ℝ},
    Continuous H → Detects k A H → ∀ (J : Kernel k A H) (c : Chains k (Edge X)),
    bounds c → (∀ d, integrate (fun e => J.lower e d) c = 0) →
    ∀ g : allowed k A, (∀ e, g.val e = integrate (fun y => J.trace y e) c) →
    ∃ z : closed k X, pull (RudolphSmall.incl A) z = edge k A g

end
end Frontier.RudolphFlux
