module

public import Frontier.RudolphLabels9D.Proofs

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

def onVertex {Z ι : Type} [TopologicalSpace Z]
    (p : ι → Tri Z) (h : C(R,Δ2)) (c : Mark) (i : ι) := p i (h (pointAt c))

abbrev Orbit_Stmt : Prop :=
  ∀ {Z ι : Type} [TopologicalSpace Z] [T2Space Z] [Fintype ι]
    {f : C(Z,R)} {w : Z ≃ₜ Z} {A B u : Equiv.Perm ι} {p n : ι → Tri Z}
    {d e : Tri R} {h : C(R,Δ2)},
    IsCoveringMapOn f ordinary → Atlas d e h → Faces f d p → Faces f e n → Both A B p n →
    (∀ i, (⟨w,w.continuous⟩ : C(Z,Z)).comp (p i) = p (u.symm i)) →
    ∀ c : Mark,
      (∀ i, (∃ j : ℕ, u i = ((corner A B c)^j) i) →
        w (onVertex p h c i) = onVertex p h c i ∧ f (onVertex p h c i) = pointAt c) ∧
      ∀ (g : Core → Z) (θ : ℝ), IsOpenEmbedding g → Germ f c g →
        (∀ z, w (g z) = g (rotate (cis θ) z)) →
        Clocked (corner A B c) u (incident p h c (g zero)) θ (forward c)

end Frontier.RudolphLabels9
end
