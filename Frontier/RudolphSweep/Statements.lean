module

public import Frontier.RudolphThree.Proofs
public import Frontier.RudolphOriented.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSweep
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphFour Frontier.RudolphStokes Frontier.RudolphShiftHomology Frontier.RudolphSpace Frontier.RudolphHeightBoundary Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageH1 Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {x : X} {Z : FiberBundleCore X X ℤ}
    {K A : Set X} {h : Z.TotalSpace → ℝ} {F : Motion ↥A}

def lifted (le : A ⊆ K) (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    (c : C₂ (Slice Z A h)) : C₃ ↥(Z.proj ⁻¹' K) :=
  push₃ (sub Z.proj le) (prism₂ (slab D.lines (-1/2) (1/2)) c)

/-- Any preserved integral page cycle gives a filling on the cyclic pair. -/
abbrev Sweep_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {x : X} {deg : Travel x →+ ℤ}
    {Z : FiberBundleCore X X ℤ}, Regular deg Z →
    ∀ {K A : Set X} (le : A ⊆ K), ThirdZero K →
    ∀ {h : Z.TotalSpace → ℝ} {F : Motion ↥A}, Both Z (AddMonoidHom.id ℤ) h →
    ∀ (D : Return F Z h (AddMonoidHom.id ℤ) 1 x) (c : C₂ (Slice Z A h)),
    boundary2 c = 0 → preserves (D.act 1) c →
      ∃ W : C₄ ↥(Z.proj ⁻¹' K), boundary4 W - lifted le D c ∈
        away (fun y : ↥(Z.proj ⁻¹' K) => h y.val)

/-- The restriction image is isotropic for every preserved integral
cycle, including when its cup form is degenerate. -/
abbrev Isotropic_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {x : X} {deg : Travel x →+ ℤ}
    {Z : FiberBundleCore X X ℤ}, Regular deg Z →
    ∀ {K A : Set X} (le : A ⊆ K), ThirdZero K →
    ∀ {h : Z.TotalSpace → ℝ} {F : Motion ↥A}, Both Z (AddMonoidHom.id ℤ) h →
    ∀ (D : Return F Z h (AddMonoidHom.id ℤ) 1 x) (c : C₂ (Slice Z A h)),
    boundary2 c = 0 → preserves (D.act 1) c →
    ∀ (k : Type) [Field k], ∃ ω : LinearMap.BilinForm k (H1 k (Slice Z A h)),
      reads c ω ∧ ∀ t, let P := LinearMap.range (restriction k le D.lines t)
        P ≤ ω.orthogonal P

end
end Frontier.RudolphSweep
