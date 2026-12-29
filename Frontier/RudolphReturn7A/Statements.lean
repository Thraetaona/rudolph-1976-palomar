module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7A
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Fix (D : Book X) (t : ℝ) (x : X) := D.flow.go (t,x) = x

/-- At a point with two returns, either the t-return persists along the
s-periodic set, or it is isolated in its page away from the protected seam. -/
def Separate (D : Book X) (W : Set X) :=
  ∀ (s t : ℝ), s ≠ 0 → ∀ x, Fix D s x → Fix D t x →
    (∀ᶠ y in 𝓝 x, Fix D s y → Fix D t y) ∨
    (x ∉ W ∧ ∀ᶠ y in 𝓝 x, D.phase y = D.phase x → Fix D t y → y = x)

def Through (D : Book X) (W M : Set X) :=
  ∀ (s t : ℝ), s ≠ 0 → ∀ x, Fix D s x → Fix D t x →
    (∀ᶠ y in 𝓝 x, y ∈ M → Fix D s y → Fix D t y) ∨
    (x ∉ W ∧ ∀ᶠ y in 𝓝 x, D.phase y = D.phase x → Fix D t y → y = x)

abbrev Patch_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {A : Book X} {D : Book Y} {n : ℕ} {j : C(X,Y)} {V : Set X} {W : Set Y},
      Inc A D n j → 0 < n → Separate A V →
      (∀ x ∉ V, j x ∈ interior (range j) ∧ j x ∉ W) → Through D W (range j)

abbrev Combine_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {D : Book X} {W L R : Set X},
    Through D W L → Through D W R → (∀ x, x ∈ L ∨ x ∈ R) → Separate D W

end Frontier.RudolphReturn7A
end
