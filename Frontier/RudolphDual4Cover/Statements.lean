module

public import Frontier.RudolphDual4Cap.Proofs
public import Frontier.RudolphMeasured.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Cover
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphPageH1
  Frontier.RudolphPageDual Frontier.RudolphHeightBoundary Frontier.RudolphCoverRank
  Frontier.RudolphDual4Tails Frontier.RudolphDual4Rank Frontier.RudolphDual4Cap
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {ρ : Travel x →+ G} {W : FiberBundleCore X X G}

def turns (reg : Regular ρ W) (K : Set X) (u : G) (n : ℤ) :
    C(↥(W.proj ⁻¹' K), ↥(W.proj ⁻¹' K)) :=
  ⟨fun y => ⟨deck W (n • u) y.val,y.property⟩,
    ((reg.acts _).comp continuous_subtype_val).subtype_mk _⟩

def Local (k : Type) [Field k] (reg : Regular ρ W) (K A : Set X) (u : G) : Prop :=
  ∃ L, Caps k (inside W.proj K A) (turns reg K u) L

abbrev Cover_Stmt : Prop :=
  ∀ {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {x : X} {ρ : Travel x →+ G} {W : FiberBundleCore X X G}
    {l : G →+ ℤ} {h : W.TotalSpace → ℝ} {u : G}
    (le : A ⊆ K) (reg : Regular ρ W), l u = 1 → Both W l h →
    OnPair k W.proj K A → Local k reg K A u → Enough k (sub W.proj le)
end
end Frontier.RudolphDual4Cover
