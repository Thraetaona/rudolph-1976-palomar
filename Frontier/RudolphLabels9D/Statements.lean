module

public import Frontier.RudolphLabels9C.Proofs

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

/-- A positive complex power germ in an oriented chart.
The value at the pole is specified separately from inversion on the punctured disk. -/
def Germ {Z : Type} [TopologicalSpace Z] (f : C(Z,R)) (c : Mark) (g : Core → Z) :=
  f (g zero) = pointAt c ∧
   ∃ (m : ℕ) (a : ℂ) (ε : ℝ), 0 < m ∧ a ≠ 0 ∧ 0 < ε ∧
    ∀ z : Core, z ≠ zero → ‖z.val‖ < ε → f (g z) = (atMark c (a * z.val^m) : R)

def incident {Z ι : Type} [TopologicalSpace Z] [Fintype ι] (p : ι → Tri Z)
    (h : C(R,Δ2)) (c : Mark) (x : Z) : Finset ι :=
  Finset.univ.filter fun i => p i (h (pointAt c)) = x

abbrev Incident_Stmt : Prop :=
  ∀ {Z ι : Type} [TopologicalSpace Z] [T2Space Z] [Fintype ι] {f : C(Z,R)}
    {d e : Tri R} {h : C(R,Δ2)} {p : ι → Tri Z} {c : Mark} {g : Core → Z},
    Atlas d e h → Faces f d p → IsOpenEmbedding g → Germ f c g →
    (incident p h c (g zero)).Nonempty ∧
    ∃ (r : ℝ) (m : ℕ) (a : ℂ) (ε : ℝ) (z : ι → Core),
     0 < r ∧ r < 1 ∧ 0 < m ∧ a ≠ 0 ∧
     (∀ w : Core, w ≠ zero → ‖w.val‖ < ε → f (g w) = (atMark c (a * w.val^m) : R)) ∧
     Set.InjOn (fun i => (z i).val) ↑(incident p h c (g zero)) ∧
     ∀ i ∈ incident p h c (g zero), ‖(z i).val‖ < ε ∧ a * (z i).val^m = (r:ℂ) ∧
        g (z i) = p i (h (around c r 0))

end Frontier.RudolphLabels9
end
