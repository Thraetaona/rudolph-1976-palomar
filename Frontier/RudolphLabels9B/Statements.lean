module

public import Frontier.RudolphLabels9A.Proofs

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

structure Atlas (d e : Tri R) (h : C(R,Δ2)) : Prop where
  fold : Fold d e h
  zero : h ((0:ℂ):R) = zeroV
  one : h ((1:ℂ):R) = oneV
  pole : h (∞:R) = infV
  above : ∀ z : ℂ, 0 ≤ z.im → (z:R) = d (h z)
  below : ∀ z : ℂ, z.im ≤ 0 → (z:R) = e (h z)

def axis (h : C(R,Δ2)) (t : ℝ) := h ((t:ℂ):R)

abbrev Axes_Stmt : Prop :=
  ∀ {d e : Tri R} {h : C(R,Δ2)}, Atlas d e h → ∀ t : ℝ,
    (0 ≤ t → t ≤ 1 → Y (axis h t) = 0) ∧
    (1 ≤ t → X (axis h t) = 1) ∧
    (t ≤ 0 → X (axis h t) = Y (axis h t))

end Frontier.RudolphLabels9
end
