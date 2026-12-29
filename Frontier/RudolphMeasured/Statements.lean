module

public import Frontier.RudolphPageDual.Statements
public import Frontier.RudolphMonodromy.Statements
public import Frontier.RudolphScalars.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphMeasured
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCoverRank Frontier.RudolphCrossing Frontier.RudolphCircle
  Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual
  Frontier.RudolphMonodromy Frontier.RudolphHeightBoundary
noncomputable section

variable {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
  {u : G} {h : W.TotalSpace → ℝ} {x : X}

/-- Pullback for the actual deck action on all components. -/
def action (k : Type) [Field k] (R : Return F W h l u x) (g : G) :=
  pull k (⟨R.act g,(R.act g).continuous⟩ : C(Slice W A h, Slice W A h))

def Total (k : Type) [Field k] (le : A ⊆ K) (R : Return F W h l u x) : Prop :=
  let V := H1 k (Slice W A h)
  let P := LinearMap.range (restriction k le R.lines 0)
  let H := fun y : ↥(W.proj ⁻¹' K) => h y.val
  Module.Finite k V ∧ (∀ g, ∀ v ∈ P, action k R g v ∈ P) ∧
  Detects k (inside W.proj K A) H ∧
  ∀ c : C₂ (Slice W A h), boundary2 c = 0 →
    ∃ ω : LinearMap.BilinForm k V,
      (∀ z w, ω (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) = cup z w c) ∧
      (∀ x y, ω x y = -ω y x) ∧ ((2 : k) ≠ 0 → ω.IsAlt) ∧
      ∀ D, Filling R.lines (sub W.proj le) H c D → P ≤ ω.orthogonal P ∧
        (Injects k (inside W.proj K A) H D → ω.orthogonal P = P)

/-- The actual compact pair comes first. Page conclusions are available
for any based motion whenever constructed. -/
def Known (k : Type) [Field k] (le : A ⊆ K) (W : FiberBundleCore X X G) (l : G →+ ℤ) : Prop :=
  OnPair k W.proj K A ∧
    ∀ (h : W.TotalSpace → ℝ), Both W l h →
    ∀ {F : Motion ↥A} {u : G} {x : X} (R : Return F W h l u x), Total k le R

abbrev Measure_Stmt : Prop :=
  ∀ (k : Type) [Field k] {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {ρ : Travel x →+ G} {W : FiberBundleCore X X G}, Regular ρ W →
    ∀ {K A : Set X} (le : A ⊆ K) (l : G →+ ℤ), OnPair k W.proj K A → Known k le W l

abbrev Galois_Stmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {d : RudolphSmooth.Loop} {e : OpenPartialHomeomorph RudolphSmooth.E RudolphSmooth.E}
    {r a : ℝ}, RudolphTube.Tube d e r → 0 < a → a < r →
    ∀ (le : RudolphFilled.full d e a ⊆ RudolphFilled.K d e a)
      {x : ↥(RudolphSmooth.complement d)} {deg : Travel x →+ ℤ}
      {Z : FiberBundleCore ↥(RudolphSmooth.complement d) ↥(RudolphSmooth.complement d) ℤ},
      Regular deg Z →
      Module.Finite (GaloisField p 2) (RudolphCyclicRank.H2 (GaloisField p 2) Z.TotalSpace) →
      OnPair (ZMod p) Z.proj (RudolphFilled.K d e a) (RudolphFilled.full d e a) →
      Known (GaloisField p 2) le Z (AddMonoidHom.id ℤ)

end
end Frontier.RudolphMeasured
