module

public import Frontier.RudolphPassage.Proofs
public import Frontier.RudolphDual4Rank.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDual4Page
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Frontier.RudolphRealCut Frontier.RudolphXHodge Frontier.RudolphReduction Frontier.RudolphGeometry FreeAddCommGroup
open scoped unitInterval
noncomputable section

open Frontier.RudolphDual4Rank Frontier.RudolphNodeData
abbrev Lag_Stmt : Prop :=
  ∀ {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    {K A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ}
    (le : A ⊆ K) (L : Lines F p h),
    let V := H1 k ↥(level p A h)
    let P := LinearMap.range (restriction k le L 0)
    Module.Finite k V → ∀ ω : LinearMap.BilinForm k V,
      ω.Nondegenerate → P ≤ ω.orthogonal P → Enough k (sub p le) → ω.orthogonal P = P

abbrev Count_Stmt : Prop :=
  ∀ {n m : ℕ} {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : Diagram kn idx pos) (a : Fin n → ℤ) (p : ℕ) [Fact p.Prime]
    (ζ : GaloisField p 2) (rev : Equiv.Perm (Ix G.D)), Selected G a p ζ rev →
    ∀ {X : Type} [TopologicalSpace X] {K A : Set X} {F : Motion ↥A} {Z : FiberBundleCore X X ℤ}
      {h : Z.TotalSpace → ℝ} {x : X} (le : A ⊆ K) (R : Return F Z h (AddMonoidHom.id ℤ) 1 x),
    let k := GaloisField p 2
    Total k le R →
    ∀ (c : C₂ (Slice Z A h)), boundary2 c = 0 → RudolphOriented.preserves (R.act 1) c →
    let H := fun y : ↥(Z.proj ⁻¹' K) => h y.val
    ∀ D, Filling R.lines (sub Z.proj le) H c D → Enough k (sub Z.proj le) →
    let V := H1 k (Slice Z A h)
    ∃ ω : LinearMap.BilinForm k V, reads c ω ∧
    ∀ q : V ≃ₗ[k] Space G.D k, conjugates p G rev q →
      (∀ v, q (action k R 1 v) = time G.D (fun j => ζ ^ j) (q v)) →
      let f := q.toLinearMap.comp (restriction k le R.lines 0)
      let b := LinearMap.BilinForm.congr q ω
      ω.Nondegenerate → (∀ x u v, b (weight G.D x u) v = b u (weight G.D x v)) →
      let B := marked G.D (LinearMap.range f)
      (∀ i, least B (cups B b f) i → RudolphFinish.Return B (cups B b f) i p G.S) →
      B.Paired ∧ (∀ t, coefficient B t = 0) ∧ ∀ i, a i = 0

abbrev Node_Stmt : Prop :=
  ∀ {N p : ℕ} [Fact p.Prime] {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X}
    {Y C : Type} [AddCommGroup Y] [Module (ZMod p) Y] [AddCommGroup C] [Module (ZMod p) C]
    {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Finite Y] [Finite C]
    {B : Forest N} {f : (Fin N → k) →ₗ[k] V} {i : Fin N} {le : A ⊆ K}
    {R : Return F W h l u x} {T : Y ≃ₗ[ZMod p] Y} {j : C → l.ker} {s r S : ℕ}
    {z : C} {c : C₂ (Slice W A h)} {D : C₄ ↥(W.proj ⁻¹' K)},
    S ∣ s → (s : ZMod p) ≠ 0 → Total ℝ le R →
    boundary2 c = 0 → (∀ g, RudolphOriented.preserves (R.act g) c) →
    Filling R.lines (sub W.proj le) (fun y => h y.val) c D →
    Enough ℝ (sub W.proj le) → Cut B f i R T j s r z c → RudolphFinish.Return B f i p S

end
end Frontier.RudolphDual4Page
