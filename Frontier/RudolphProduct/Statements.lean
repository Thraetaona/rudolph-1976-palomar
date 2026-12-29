module

public import Frontier.RudolphMeridian.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphProduct
open Frontier.RudolphSingular Frontier.RudolphMeridian
noncomputable section

def ann (r : ℝ) := {w : ℂ | w ≠ 0 ∧ ‖w‖ < r}

structure Coordinates {X B : Type} [TopologicalSpace X] [TopologicalSpace B] (r : ℝ)
    (p : C(X,B)) (q : C(X,ℂ)) (i : C(B × ↥(ann r),X)) : Prop where
  mem : ∀ x, q x ∈ ann r
  fst : ∀ z, p (i z) = z.1
  snd : ∀ z, q (i z) = z.2.val
  inv : ∀ x, i (p x, ⟨q x, mem x⟩) = x

abbrev Product_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {r : ℝ}
    (p : C(X,B)) (q : C(X,ℂ)) (i : C(B × ↥(ann r),X)), Coordinates r p q i →
    ∀ b : B, (ContinuousMap.const B b).Homotopic (ContinuousMap.id B) →
    ∀ a : ℝ, 0 < a → a < r → ∀ s : Bool, ∃ (x : X) (t : Path x x),
      Integral t ∧ (∀ u, p (t u) = b) ∧ (∀ u, q (t u) = (a : ℂ) * angle s u)

end
end Frontier.RudolphProduct
