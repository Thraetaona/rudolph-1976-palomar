module

public import Frontier.RudolphPhase.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFlight
open Frontier.RudolphPhase
open scoped unitInterval
noncomputable section

variable {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]

structure Motion (X : Type) [TopologicalSpace X] where
  go : C(ℝ × X,X)
  start : ∀ x, go (0,x) = x
  add : ∀ t u x, go (t,go (u,x)) = go (t+u,x)

def Advances {A : Set X} (φ : C(↥A,Circle)) (F : Motion ↥A) : Prop :=
  ∀ t x, φ (F.go (t,x)) = cis t * φ x

/-- Jointly continuous real-time lift and its product coordinates.
The domain includes every point over the given subset. -/
structure Lines {A : Set X} (F : Motion ↥A) (p : Y → X) (h : Y → ℝ) where
  up : Motion ↥(p ⁻¹' A)
  proj : ∀ t y, A.restrictPreimage p (up.go (t,y)) = F.go (t,A.restrictPreimage p y)
  time : ∀ t y, h (up.go (t,y)).val = t + h y.val
  product : ↥(level p A h) × ℝ ≃ₜ ↥(p ⁻¹' A)
  line : ∀ y v, product (y,v) = up.go (v,⟨y.val,y.property.1⟩)

variable {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ}
  {q : V → X} {k : V → ℝ}

/-- A map of coverings translating height down by c has a single page
factor b, independent of height over all components. -/
def Carries (L : Lines F p h) (M : Lines F q k)
    (f : Y → V) (c : ℝ) (b : ↥(level p A h) → ↥(level q A k)) : Prop :=
  ∀ y v, f (L.product (y,v)).val = (M.product (b y,v-c)).val

abbrev Lift_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {φ : C(↥A,Circle)} {F : Motion ↥A}, Advances φ F →
    ∀ {p : Y → X}, IsCoveringMap p → ∀ {h : Y → ℝ}, Continuous h →
    (∀ y, ∀ hy : p y ∈ A, cis (h y) = φ ⟨p y,hy⟩) → Nonempty (Lines F p h)

abbrev Map_Stmt : Prop :=
  ∀ {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ} {q : V → X} {k : V → ℝ}
    (L : Lines F p h) (M : Lines F q k), IsCoveringMap q →
    ∀ (f : C(Y,V)) (c : ℝ), (∀ y, q (f y) = p y) → (∀ y, k (f y) = h y - c) →
      ∃! b : C(↥(level p A h),↥(level q A k)), Carries L M f c b

abbrev Homeo_Stmt : Prop :=
  ∀ {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
    {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ} {q : V → X} {k : V → ℝ}
    (L : Lines F p h) (M : Lines F q k), IsCoveringMap p → IsCoveringMap q →
    ∀ (f : Y ≃ₜ V) (c : ℝ), (∀ y, q (f y) = p y) → (∀ y, k (f y) = h y - c) →
      ∃! b : ↥(level p A h) ≃ₜ ↥(level q A k), Carries L M f c b

end
end Frontier.RudolphFlight
