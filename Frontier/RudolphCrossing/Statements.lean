module

public import Frontier.RudolphActualPair.Proofs
public import Frontier.RudolphCoverRank.Statements
public import Frontier.RudolphStokes.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphCrossing
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphCochainCover
  Frontier.RudolphCochainEnds Frontier.RudolphStep Frontier.RudolphCoverRank
  Frontier.RudolphActualPair Frontier.RudolphStokes
open scoped unitInterval
noncomputable section

variable {X k : Type} [TopologicalSpace X] [Field k] {A : Set X}

/-- Cap with the last three vertices after the initial edge, in the
Alexander-Whitney order. This chain uses absolute edges throughout. -/
def cap (b : co k A Δ3) : C₄ X →+ Chains k (Edge X) :=
  FreeAddCommGroup.lift fun d =>
    Finsupp.single (e01 (f3 (d4 d))) (b (gen k A (d0 d)))

def face (k : Type) [Field k] (a : Tri X) : Chains k (Edge X) :=
  Finsupp.single (e01 a) 1 + Finsupp.single (e12 a) 1 - Finsupp.single (e02 a) 1

def bounds (v : Chains k (Edge X)) : Prop :=
  v ∈ Submodule.span k (Set.range (face (X := X) k))

def compactExact (b : co k A Δ3) : Prop :=
  ∃ (L : Set X) (u : co k A Δ2), IsCompact L ∧ Near L u ∧ cob k A u = b

/-- Only injectivity in degree three is needed. The cochains tested
vanish off the zero level and are already exact without supports. -/
def Injects (k : Type) [Field k] (A : Set X) (H : X → ℝ) (D : C₄ X) : Prop :=
  ∀ b : co k A Δ3, Near (zeroSet H) b → b ∈ LinearMap.range (cob k A) →
    bounds (cap b D) → compactExact b

abbrev Extend_Stmt : Prop :=
  ∀ (k : Type) [Field k] {X : Type} [TopologicalSpace X] (A : Set X)
    (H : X → ℝ), Detects k A H → ∀ g : allowed k A,
    compactExact (second H (diff k A g)) ↔
      ∃ z : closed k X, pull (RudolphSmall.incl A) z = edge k A g

/-- One direction of the boundary argument requires no cap injectivity. -/
abbrev Cross_Stmt : Prop :=
  ∀ (k : Type) [Field k] {X : Type} [TopologicalSpace X] (A : Set X)
    (H : X → ℝ), Continuous H → Detects k A H → ∀ D : C₄ X, Injects k A H D →
    ∀ g : allowed k A, (∀ z : closed k X, vol z (secondRaw H g.val) D = 0) →
      ∃ z : closed k X, pull (RudolphSmall.incl A) z = edge k A g

end
end Frontier.RudolphCrossing
