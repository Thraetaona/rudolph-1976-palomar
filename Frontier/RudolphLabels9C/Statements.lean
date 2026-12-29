module

public import Frontier.RudolphLabels9B.Proofs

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

inductive Mark where
  | one | pole | zero
  deriving DecidableEq

def forward : Mark → Bool
  | .zero => true
  | _ => false

def corner {ι : Type} (A B : Equiv.Perm ι) : Mark → Equiv.Perm ι
  | .one => A
  | .pole => B
  | .zero => A*B

def pointAt : Mark → R
  | .one => ((1:ℂ):R)
  | .pole => ∞
  | .zero => ((0:ℂ):R)

def atMark (c : Mark) (z : ℂ) : ℂ :=
  match c with
  | .one => 1 + z
  | .pole => z⁻¹
  | .zero => z

def around (c : Mark) (r t : ℝ) : R :=
  (atMark c ((r:ℂ) * (cis (sense (forward c) t) : ℂ)):R)

abbrev Transit_Stmt : Prop :=
  ∀ {Z ι : Type} [TopologicalSpace Z] {f : C(Z,R)}
    {d e : Tri R} {h : C(R,Δ2)} {A B : Equiv.Perm ι} {p n : ι → Tri Z},
    IsCoveringMapOn f ordinary → Atlas d e h → Faces f d p → Faces f e n → Both A B p n →
    ∀ {r : ℝ}, 0 < r → r < 1 → ∀ (c : Mark) (g : C(I,Z)),
    (∀ t : I, f (g t) = around c r t) →
    ∀ i : ι, g 0 = p i (h (around c r 0)) →
    g 1 = p (corner A B c i) (h (around c r 0))

end Frontier.RudolphLabels9
end
