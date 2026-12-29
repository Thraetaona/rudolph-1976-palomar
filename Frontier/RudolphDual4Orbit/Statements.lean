module

public import Frontier.RudolphDual4Pullback.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Orbit
open Canon Set Topology Frontier.RudolphDual4Compact Frontier.RudolphDual4Gauge
  Frontier.RudolphDual4Tails Frontier.RudolphDual4Cover Frontier.RudolphDual4Pullback
  Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphHeightBoundary
  Frontier.RudolphCoverRank Frontier.RudolphPageDual
noncomputable section

abbrev Factor_Stmt : Prop :=
  ∀ {D M : Type} [TopologicalSpace D] [TopologicalSpace M] [T2Space M]
    {t : ℤ → C(D,D)} {h : D → ℝ} {f : C(D,M)},
    Shifts t → Level t h → Continuous h → (∀ a b, IsCompact (h ⁻¹' Icc a b)) →
    IsCoveringMap f → (∀ n x, f (t n x) = f x) →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (p : C(D,Y)) (q : C(Y,M)), Cyclic p t ∧ IsLocalHomeomorph q ∧ q.comp p = f

abbrev Orbit_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {x : X} {ρ : Travel x →+ G} {W : FiberBundleCore X X G}
    {l : G →+ ℤ} {h : W.TotalSpace → ℝ} {u : G}
    (reg : Regular ρ W), l u = 1 → Both W l h → IsCompact K →
    IsTopologicalManifoldWithBoundary 4 (↥K) → manifoldBoundary 4 (↥K) = Subtype.val ⁻¹' A →
    Class (↥K) → Oriented (inside W.proj K A) (turns reg K u)

end
end Frontier.RudolphDual4Orbit
