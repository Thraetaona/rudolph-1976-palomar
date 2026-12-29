module

public import Frontier.RudolphOriented.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphRealCut
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual
  Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented
  Frontier.RudolphLagFinish Frontier.RudolphXHodge Frontier.RudolphReduction
  Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler
  Frontier.RudolphEichlerDivisors
open scoped Classical
noncomputable section

/-- Only the map on the annihilator is needed, never an arbitrary extension.
The motion is the pullback on the very same uncut page. -/
structure Surgery {V H : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]
    (b : LinearMap.BilinForm ℝ V) (t : Module.End ℝ V)
    (ω : LinearMap.BilinForm ℝ H) (U : Module.End ℝ H) where
  seam : Submodule ℝ V
  iso : seam ≤ b.orthogonal seam
  invariant : ∀ x, t x ∈ seam ↔ x ∈ seam
  proj : b.orthogonal seam →ₗ[ℝ] H
  onto : Function.Surjective proj
  cap : ∀ x y, ω (proj x) (proj y) = b x.val y.val
  motion : ∀ x y, t x.val = y.val → U (proj x) = proj y

/-- A deck element on the actual refined page and the selected prime.
No signed trace sum, Lagrangian, dual sequence or interior action is supplied. -/
abbrev Real_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X} (le : A ⊆ K)
    (R : Return F W h l u x), Total ℝ le R →
    ∀ (c : C₂ (Slice W A h)), boundary2 c = 0 →
    ∀ g, RudolphOriented.preserves (R.act g) c →
      let H₀ := fun y : ↥(W.proj ⁻¹' K) => h y.val
      ∀ D, Filling R.lines (sub W.proj le) H₀ c D → Injects ℝ (inside W.proj K A) H₀ D →
      let V := H1 ℝ (Slice W A h)
      ∃ b : LinearMap.BilinForm ℝ V, reads c b ∧ (b.Nondegenerate →
        ∀ {N : ℕ} (B : Forest N) {k E : Type} [Field k] [AddCommGroup E] [Module k E]
          (f : (Fin N → k) →ₗ[k] E) (i : Fin N) (p S : ℕ) [Fact p.Prime]
          {Y Z : Type} [AddCommGroup Y] [Module (ZMod p) Y] [Finite Y]
          [AddCommGroup Z] [Module (ZMod p) Z] [Finite Z]
          (s r : ℕ) (T : Y →ₗ[ZMod p] Y) (P : Points B f i p s r T Z),
        S ∣ s → (s : ZMod p) ≠ 0 →
        ∀ {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
          (ω : LinearMap.BilinForm ℝ H) (J : H ≃ₗ[ℝ] H) (U : Module.End ℝ H),
          Compatible ω J U → Surgery b (action ℝ R g) ω U →
          ∀ (m : ℕ) (A : Fin m → Atlas),
          let L := fun i => (A i).curve
          Nonempty (Action L J U) →
          ∀ e : (Σ a, FixedPlace (L a)) ≃ Center P,
            (∀ v, ((L v.1).place v.2.val).angle = turn P (e v)) →
              RudolphFinish.Return B f i p S)

end
end Frontier.RudolphRealCut
