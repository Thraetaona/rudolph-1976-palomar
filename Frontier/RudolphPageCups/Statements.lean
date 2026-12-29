module

public import Frontier.RudolphPageH1.Proofs
public import Frontier.RudolphCircle.Proofs
public import Frontier.RudolphZZZStep.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPageCups
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSingular
  Frontier.RudolphPageH1 Frontier.RudolphCircle FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {k : Type} [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def cup (z w : closed k X) : C₂ X →+ k :=
  lift fun d => z.val (e01 d) * w.val (e12 d)

/-- The line product dρ ∪ w, with exactly the step convention of RudolphStep. -/
def line (h : X → ℝ) (w : closed k X) : Tri X → k := fun d =>
  (RudolphStep.step k h (e01 d 1) - RudolphStep.step k h (e01 d 0)) * w.val (e12 d)

def volume (z : closed k X) (a : Tri X → k) : C₃ X →+ k :=
  lift fun d => z.val (e01 (f3 d)) * a (f0 d)

abbrev Form_Stmt : Prop :=
  ∀ (k X : Type) [Field k] [TopologicalSpace X] (c : C₂ X), boundary2 c = 0 →
    ∃ ω : LinearMap.BilinForm k (H1 k X),
      (∀ z w : closed k X, ω (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) = cup z w c) ∧
      (∀ x y, ω x y = -ω y x) ∧ ((2 : k) ≠ 0 → ω.IsAlt)

variable {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ}

/-- Each summand is evaluated on the geometric three-chain swept by
the given page cycle between adjacent integral levels. -/
def layers (L : Lines F p h) (c : C₂ ↥(level p A h)) (z : closed k ↥(p ⁻¹' A))
    (a : Tri ↥(p ⁻¹' A) → k) (n : ℤ) : k :=
  volume z a (prism₂ (slab L (n:ℝ) ((n:ℝ)+1)) c)

/-- The whole arithmetic line of prisms with one common orientation.
Each cycle in each component receives the same coefficient. No deck orbit
period or preferred component occurs. The sign in area compensates for
placing the vertical edge in the middle of the ordered cup. -/
abbrev Fibers_Stmt : Prop :=
  ∀ (k : Type) [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ} (L : Lines F p h)
    (c : C₂ ↥(level p A h)), boundary2 c = 0 →
    ∃ (ω : LinearMap.BilinForm k (H1 k ↥(level p A h)))
      (area : closed k ↥(p ⁻¹' A) →ₗ[k] (Tri ↥(p ⁻¹' A) → k) →ₗ[k] k),
      (∀ z w, ω (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) = cup z w c) ∧
      (∀ z a, (Function.support (layers L c z a)).Finite →
        area z a = -(∑ᶠ n, layers L c z a n)) ∧
      ∀ z w,
        let a := line (fun y : ↥(p ⁻¹' A) => h y.val) w
        (∀ n, n ≠ -1 → layers L c z a n = 0) ∧
        ∀ t, area z a = ω (pull k (slice L t) (Submodule.Quotient.mk z))
                           (pull k (slice L t) (Submodule.Quotient.mk w))

end
end Frontier.RudolphPageCups
