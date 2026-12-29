module

public import Frontier.RudolphReturn7Current.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7F
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A real book time has an actual rotational coordinate near this point in its
page. The coordinate has a chosen sense, without any assertion yet about the
orientation induced by a particular homology cycle. -/
def Zoom (D : Book X) (t : ℝ) (x : X) :=
  ∃ (u : X → ℂ) (v : Circle) (S : Set X),
    ContinuousAt u x ∧ u x = 0 ∧ v ≠ 1 ∧ S ∈ 𝓝 x ∧
    InjOn u (S ∩ {y | D.phase y = D.phase x}) ∧
    ∀ᶠ y in 𝓝 x, u (D.flow.go (t,y)) = (v:ℂ) * u y

abbrev Magnify_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Book X} {D : Book Y}
    {n : ℕ} {j : C(X,Y)} {t : ℝ} {x : X},
      Inc A D n j → IsEmbedding j → 0 < n → j x ∈ interior (range j) →
      Zoom A (t/n) x → Zoom D t (j x)

/-- At a point with two returns, either the t-return persists along the
s-periodic set, or it is isolated in its page away from the protected seam. -/
def Rotational (D : Book X) (W : Set X) :=
  ∀ (s t : ℝ), s ≠ 0 → ∀ x, Fix D s x → Fix D t x →
    (∀ᶠ y in 𝓝 x, Fix D s y → Fix D t y) ∨
    (x ∉ W ∧ Zoom D t x)

def Across (D : Book X) (W M : Set X) :=
  ∀ (s t : ℝ), s ≠ 0 → ∀ x, Fix D s x → Fix D t x →
    (∀ᶠ y in 𝓝 x, y ∈ M → Fix D s y → Fix D t y) ∨
    (x ∉ W ∧ Zoom D t x)

abbrev Patch_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {A : Book X} {D : Book Y} {n : ℕ} {j : C(X,Y)} {V : Set X} {W : Set Y},
      Inc A D n j → 0 < n → Rotational A V →
      (∀ x ∉ V, j x ∈ interior (range j) ∧ j x ∉ W) → Across D W (range j)

abbrev Combine_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {D : Book X} {W L R : Set X},
    Across D W L → Across D W R → (∀ x, x ∈ L ∨ x ∈ R) → Rotational D W

end Frontier.RudolphReturn7F
end
