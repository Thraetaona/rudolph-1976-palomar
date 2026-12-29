module

public import Frontier.RudolphResolution.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHelix
open Frontier.RudolphPhase Frontier.RudolphCircle Frontier.RudolphZSurface Set
open scoped unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Fiber (i : C(Y,X)) (a : C(Circle,X)) := ↥(i ⁻¹' {a 1})
def loop (a : C(Circle,X)) : Path (a 1) (a 1) := RudolphCircle.turn.map a.continuous

/-- Angle coordinates in base turns, with p turns per lifted circle.
Equality of components is a path test inside the actual inverse image. -/
structure Circles (i : C(Y,X)) (a : C(Circle,X)) (p : ℕ)
    (step : Fiber i a → Fiber i a) where
  walk : Fiber i a → C(ℝ,Y)
  start : ∀ b, walk b 0 = b.val
  proj : ∀ b t, i (walk b t) = a (cis t)
  stepAt : ∀ b (n : ℕ), walk b n = (step^[n] b).val
  period : ∀ b t u, walk b t = walk b u ↔ ((t-u)/p : ℝ) ∈ Set.range Int.cast
  part : ∀ b y, JoinedIn (i ⁻¹' range a) b.val y ↔ y ∈ range (walk b)
  whole : ∀ y ∈ i ⁻¹' range a, ∃ b, y ∈ range (walk b)
  orbit : ∀ b c, JoinedIn (i ⁻¹' range a) b.val c.val ↔ ∃ n : ℕ, step^[n] b = c

abbrev Circles_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {i : C(Y,X)} {a : C(Circle,X)} {p : ℕ}, IsCoveringMap i → Topology.IsEmbedding a → 0 < p →
    ∀ step : Fiber i a → Fiber i a,
      (∀ b, ∃ q : Path b.val (step b).val, ∀ t, i (q t) = loop a t) →
      (∀ b, ∀ n : ℕ, step^[n] b = b ↔ p ∣ n) →
      Nonempty (Circles i a p step)

/-- At a fixed circle, the actual map is rotation through a single
angle satisfying the two oriented lift congruences. -/
abbrev Angle_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {i : C(Y,X)} {a : C(Circle,X)} {p : ℕ} {step : Fiber i a → Fiber i a},
    IsCoveringMap i → Function.Injective a → 0 < p → ∀ C : Circles i a p step,
    ∀ (v : C(Y,Y)) (s r n : ℕ) (q : ℝ),
      (∀ y z, i y = a z → i (v y) = a (cis ((p:ℝ)^(2*r+1)*q)*z)) →
      ∀ b, JoinedIn (i ⁻¹' range a) b.val (v b.val) →
      v^[s] b.val = (step^[s*n] b).val →
      ∃ θ : ℝ, Lift p s r ((n:ℝ)/p) q θ ∧
        ∀ t, v (C.walk b t) = C.walk b (t+p*θ)

end
end Frontier.RudolphHelix
