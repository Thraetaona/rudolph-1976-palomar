module

public import Frontier.Portfolio08Exterior.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.Portfolio08Charts
open Canon Set Frontier.RudolphSmooth Frontier.RudolphTube Frontier.Portfolio08Exterior
open Frontier.Portfolio08Double Frontier.Portfolio08Kernel

abbrev V := Fin 4 → ℝ

/-- An ambient chart. Includes the corner locus where the new wall and
the exterior of the boundary knot meet. -/
abbrev Charts_Stmt : Prop :=
  ∀ d e r, Tube d e r → ∀ a, 0 < a → a < r →
    ∀ x ∈ RudolphDiskExterior.exterior e a, ∃ f : OpenPartialHomeomorph E V,
      x ∈ f.source ∧ ∀ z ∈ f.source, z ∈ RudolphDiskExterior.exterior e a ↔ 0 ≤ f z 0

abbrev Base_Stmt : Prop :=
  ∀ d e r, Tube d e r → ∀ a, 0 < a → a < r →
    IsTopologicalManifoldWithBoundary 4 (X d e a) ∧ manifoldBoundary 4 (X d e a) = edge d e a

/-- Intrinsic boundary, path connectedness and actual rational homology
for the two-sheeted filling. -/
abbrev Cover_Stmt : Prop :=
  ∀ d e r, Tube d e r → ∀ a, 0 < a → a < r →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      (p : C(Y,X d e a)) (s : C(Y,Y)), Double p s → IsPathConnected (p ⁻¹' edge d e a) →
      Halves Y → IsTopologicalManifoldWithBoundary 4 Y ∧
        manifoldBoundary 4 Y = p ⁻¹' edge d e a ∧ PathConnectedSpace (B Y) ∧ Middle Y

end Frontier.Portfolio08Charts
