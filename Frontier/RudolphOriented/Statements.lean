module

public import Frontier.RudolphMeasured.Statements
public import Frontier.RudolphLagFinish.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphOriented
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual
  Frontier.RudolphMonodromy Frontier.RudolphMeasured
noncomputable section
variable {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
  {u : G} {h : W.TotalSpace → ℝ} {x : X}

def preserves (v : X ≃ₜ X) (c : C₂ X) : Prop :=
  ∃ b : C₃ X, push₂ ⟨v,v.continuous⟩ c - c = boundary3 b

def reads (c : C₂ X) (ω : LinearMap.BilinForm k (H1 k X)) : Prop :=
  ∀ z w, ω (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) = cup z w c

/-- Preserve just the integral fundamental class. Its actual representative
can change by a boundary under the page transformation. -/
abbrev Symplectic_Stmt : Prop :=
  ∀ (k X : Type) [Field k] [TopologicalSpace X] (v : X ≃ₜ X) (c : C₂ X),
    preserves v c → ∀ ω : LinearMap.BilinForm k (H1 k X), reads c ω →
      ∃ T : H1 k X ≃ₗ[k] H1 k X,
        T.toLinearMap = pull k ⟨v,v.continuous⟩ ∧ ∀ a b, ω (T a) (T b) = ω a b

/-- The same data for real cuts and the quadratic splitting field. -/
abbrev Oriented_Stmt : Prop :=
  ∀ {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X} (le : A ⊆ K)
    (R : Return F W h l u x), Total k le R →
    ∀ (c : C₂ (Slice W A h)), boundary2 c = 0 →
    ∀ g, preserves (R.act g) c →
      let H := fun y : ↥(W.proj ⁻¹' K) => h y.val
      ∀ D, Filling R.lines (sub W.proj le) H c D → Injects k (inside W.proj K A) H D →
      let f := restriction k le R.lines 0
      let V := H1 k (Slice W A h)
      ∃ (ω : LinearMap.BilinForm k V) (T : V ≃ₗ[k] V),
        reads c ω ∧ ω.IsRefl ∧ T.toLinearMap = action k R g ∧
        (∀ a b, ω (T a) (T b) = ω a b) ∧
        (∀ a ∈ LinearMap.range f, T a ∈ LinearMap.range f) ∧
        ω.orthogonal (LinearMap.range f) = LinearMap.range f

end
end Frontier.RudolphOriented
