module

public import Frontier.RudolphShiftCoefficients.Proofs
public import Frontier.RudolphZZZCochainCover.Proofs
public import Frontier.RudolphZZCochainLaurent.Proofs
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFieldShift
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphShiftHomology
  Frontier.RudolphCochainEnds Frontier.RudolphCochainCover
noncomputable section
variable {X : Type} [TopologicalSpace X] {x : X} {deg : Travel x →+ ℤ}
  {Z : FiberBundleCore X X ℤ}

/-- Plus one on the actual cover. -/
def up (R : Regular deg Z) : Z.TotalSpace ≃ₜ Z.TotalSpace where
  toFun := deck Z 1
  invFun := deck Z (-1)
  continuous_toFun := R.acts _
  continuous_invFun := R.acts _
  left_inv := by
    rintro ⟨a,i⟩
    change ℤ at i
    exact congrArg (fun n : ℤ => (⟨a,n⟩ : Z.TotalSpace)) (neg_add_cancel_left (1:ℤ) i)
  right_inv := by
    rintro ⟨a,i⟩
    change ℤ at i
    exact congrArg (fun n : ℤ => (⟨a,n⟩ : Z.TotalSpace)) (add_neg_cancel_left (1:ℤ) i)

def act (k : Type) [Field k] (R : Regular deg Z) :=
  push k (RudolphCochainCover.translate ∅ (up R) (fun _ => Iff.rfl) Δ2)

abbrev Field_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x : X} (t : Path x x), Integral t →
    ∀ (deg : Travel x →+ ℤ), deg (cls t) = 1 →
    ∀ (Z : FiberBundleCore X X ℤ) (R : Regular deg Z) (k : Type) [Field k],
    ∀ c : Chains k (RudolphCochainCover.Rel (∅ : Set Z.TotalSpace) Δ2), rel2 k ∅ c = 0 →
      ∃ v y, rel2 k ∅ v = 0 ∧ act k R v - v = c - rel3 k ∅ y

end
end Frontier.RudolphFieldShift
