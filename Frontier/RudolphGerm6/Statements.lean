module

public import Frontier.RudolphFull6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphGerm6
open Function Filter Topology Set Frontier.RudolphSplit6
variable {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X] {w : Z → Z} {x : Z}


/-- A single local coordinate for first return. At a boundary point the coordinate
need only parametrize the points in the space. No open image is required. -/
def Coordinate (w : Z → Z) (x : Z) :=
  ∃ (u : Z → ℂ) (S : Set Z) (f : ℂ → ℂ) (c : ℂ),
    ContinuousAt u x ∧ S ∈ 𝓝 x ∧ InjOn u S ∧ HasStrictDerivAt f c (u x) ∧
      ∀ᶠ y in 𝓝 x, u (w^[minimalPeriod w x] y) = f (u y)

abbrev Local_Stmt : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] {w : Z → Z} {m : ℕ} {x : Z},
    Continuous w → 0 < m → (∀ y, w^[m] y = y) → Coordinate w x →
      ∀ t : ℕ, w^[t] x = x →
        (∀ᶠ y in 𝓝 x, w^[t] y = y) ∨ (∀ᶠ y in 𝓝 x, w^[t] y = y → y = x)

abbrev Powers_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X} {g : X → X}
    {m : ℕ}, IsCompact A → Continuous g → ∀ h : MapsTo g A A,
    0 < m → (∀ x ∈ A, g^[m] x = x) →
    (∀ x, Coordinate (h.restrict g A A) x) → ∀ k : ℕ, Split A (g^[k])

end Frontier.RudolphGerm6
end
