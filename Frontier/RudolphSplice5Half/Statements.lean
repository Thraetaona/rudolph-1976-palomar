module

public import Frontier.RudolphSplice5Clip.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip
namespace Frontier.RudolphSplice5Half

def leaf (u : ℂ) (w : Circle) : E := (u,Real.sqrt (1-normSq u) • (w:ℂ))

/-- The part below level t is exactly standard. The second component is
the parametrized boundary of the parent torus on that entire arc. -/
structure Flat (s t A : ℝ) (T : Chart) (a : ℝ) : Prop where
  outside_iff : ∀ x : E, x ∈ sphere3 → s*x.1.im ≤ t →
    (x ∈ outside T a ↔ normSq x.1 ≤ A)
  edge : ∀ u : ℂ, normSq u = A → s*u.im ≤ t → Port T a id (leaf u)

structure Half (s t η A : ℝ) (T : Chart) (a : ℝ) (F : E → E) : Prop where
  cont : ContinuousOn F (outside T a)
  inj : InjOn F (outside T a)
  image : F '' outside T a = outside T a ∩ {x | η ≤ s*x.1.im}
  straight : ∀ x : E, x ∈ sphere3 → t ≤ s*x.1.im → F x = x
  seam : ∀ u : ℂ, normSq u ≤ A → η = s*u.im → Port T a F (leaf u)
  periphery : ∀ u : ℂ, normSq u = A → η ≤ s*u.im → s*u.im ≤ t → Port T a F (leaf u)

abbrev Half_Stmt : Prop :=
  ∀ {s t η A : ℝ} {T a}, s^2 = 1 → t^2 < A → A < 1 → η < t →
    Tube T a → Flat s t A T a → ∃ F, Half s t η A T a F

abbrev Leaf_Stmt : Prop :=
  (∀ x ∈ sphere3, leaf x.1 (direction x.2) = x) ∧
    ∀ u, normSq u < 1 → ∀ w, leaf u w ∈ sphere3 ∧ direction (leaf u w).2 = w

end Frontier.RudolphSplice5Half
end
