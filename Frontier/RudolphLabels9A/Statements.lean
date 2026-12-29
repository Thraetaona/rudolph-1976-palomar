module

public import Frontier.RudolphLive8.Proofs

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

/-- Direction of the lift taking the positive sheet i to the positive sheet A i.
At 0 it is positive, at 1 and the pole it is negative. -/
def step (positive : Bool) (m : ℕ) := cis (sense positive (1 / (m:ℝ)))

def Clocked {ι : Type} (A u : Equiv.Perm ι) (S : Finset ι) (θ : ℝ) (positive : Bool) :=
  ∃ k : ℕ, k < S.card ∧
    (∀ i ∈ S, u i = (A^k) i) ∧
    (∀ i ∈ S, ∀ j : ℕ, (A^j) i = i ↔ S.card ∣ j) ∧
    Angle θ (sense (!positive) (k / (S.card:ℝ)))

abbrev Wheel_Stmt : Prop :=
  ∀ {ι : Type} (A u : Equiv.Perm ι) (S : Finset ι) (θ : ℝ) (positive : Bool)
    (m : ℕ) (z : ι → ℂ) (b : ℂ),
    0 < m → b ≠ 0 → S.Nonempty → Set.InjOn z ↑S →
    (∀ i ∈ S, z i ^ m = b) →
    (∀ i ∈ S, A i ∈ S ∧ z (A i) = (step positive m : ℂ) * z i) →
    (∀ i ∈ S, u i ∈ S ∧ z (u i) = (cis (-θ) : ℂ) * z i) →
    S.card = m ∧ Clocked A u S θ positive

end Frontier.RudolphLabels9
end
