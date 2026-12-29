module

public import Frontier.RudolphCohom6Parts.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Blocks

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5
open Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Locus Frontier.RudolphCohom6Restrict
open Frontier.RudolphReduce5 Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Moves
  Frontier.RudolphTowers Frontier.RudolphPlaces Frontier.RudolphYLine Frontier.RudolphRimAction
  Frontier.RudolphZSurface
open Frontier.RudolphCohom6Collar
open Frontier.RudolphCohom6Disks
open Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Identify
open scoped Classical
open Frontier.RudolphCohom6Parts Frontier.RudolphCohom6Cup

structure Blocks (d : C₂ X) (b : LinearMap.BilinForm ℝ (H1 ℝ X)) where
  finite : Finset (ZerothHomotopy X)
  cycle : ∀ q : ZerothHomotopy X, C₂ ↥(part q)
  closed : ∀ q, boundary2 (cycle q) = 0
  outside : ∀ q ∉ finite, cycle q = 0
  assemble : d = ∑ q ∈ finite, push₂ (inc (part q)) (cycle q)
  form : ∀ q : ZerothHomotopy X, LinearMap.BilinForm ℝ (Coh q)
  paired : ∀ q, reads (cycle q) (form q)
  chart : H1 ℝ X ≃ₗ[ℝ] ((q : ZerothHomotopy X) → Coh q)
  restrict : ∀ x q, chart x q = pull ℝ (inc (part q)) x
  action : ∀ (v : X ≃ₜ X) x q,
    chart (pull ℝ (⟨v,v.continuous⟩ : C(X,X)) x) q = pull ℝ (arrow v q) (chart x (next v q))
  orthogonal : ∀ x y, b x y = ∑ q ∈ finite, form q (chart x q) (chart y q)

abbrev Blocks_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d : C₂ X} {b : LinearMap.BilinForm ℝ (H1 ℝ X)},
    boundary2 d = 0 → reads d b → Nonempty (Blocks d b)

abbrev Detect_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d : C₂ X} {b : LinearMap.BilinForm ℝ (H1 ℝ X)},
    b.Nondegenerate → ∀ P : Blocks d b, (∀ q, (P.form q).Nondegenerate) ∧
      (∀ q ∉ P.finite, Subsingleton (Coh q)) ∧
      ∀ v : X ≃ₜ X, (∀ x y, b (pull ℝ (⟨v,v.continuous⟩ : C(X,X)) x)
        (pull ℝ (⟨v,v.continuous⟩ : C(X,X)) y) = b x y) →
        ∀ q x y, P.form q (pull ℝ (arrow v q) x) (pull ℝ (arrow v q) y) =
          P.form (next v q) x y

end Frontier.RudolphCohom6Blocks
end
