module

public import Frontier.RudolphLabels9E.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Set Topology Filter
open scoped Classical OnePoint unitInterval
open Frontier.RudolphPhase Frontier.RudolphPatternChart Frontier.RudolphSingular
  Frontier.RudolphTiles8Sphere Frontier.RudolphTiles8Lift Frontier.RudolphTiles8Pair
  Frontier.RudolphStar8 Frontier.RudolphFold8 Frontier.RudolphMesh8 Frontier.RudolphBridge8
  Frontier.RudolphCount8 Frontier.RudolphCaps5Glue
namespace Frontier.RudolphLabels9

/-- A single orientation convention on the local charts at all fixed points.
No connectedness and no regularity away from the indicated disks are included. -/
def LocalCharts {Z α : Type} [TopologicalSpace Z] (f : C(Z,R)) (w : Z ≃ₜ Z)
    (b : α ≃ {x // w x = x}) (θ : α → ℝ) (rev : Bool) :=
  ∀ t, ∃ (c : Mark) (g : Core → Z), g zero = (b t).val ∧ IsOpenEmbedding g ∧ Germ f c g ∧
    ∀ z, w (g z) = g (rotate (cis (sense rev (θ t))) z)

abbrev Label_Stmt : Prop :=
  ∀ {Z α ι : Type} [TopologicalSpace Z] [T2Space Z] [Fintype ι]
    {f : C(Z,R)} {w : Z ≃ₜ Z} {A B u : Equiv.Perm ι} {p n : ι → Tri Z}
    {b : α ≃ {x // w x = x}} {θ : α → ℝ} {rev : Bool},
    Cover f w → Mosaic f w A B u p n → LocalCharts f w b θ rev → Labels A B u θ

open Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphCaps5Mount
  Frontier.RudolphCaps5Moves Frontier.RudolphTowers

abbrev Actual_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {U : Set Y} (D : Capped i a v U P) [T2Space (Space D.γ)]
    {F : C(Space D.γ,R)} {ι : Type} [Fintype ι] {A B u : Equiv.Perm ι}
    {pos neg : ι → Tri (Space D.γ)},
    Cover F D.w → Mosaic F D.w A B u pos neg →
    (∀ k, D.w (disk D.γ k zero) = disk D.γ k zero → ∃ c, Germ F c (disk D.γ k)) →
    Labels A B u (RudolphEichler.turn P)

end Frontier.RudolphLabels9
end
