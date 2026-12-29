module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphJoined8.Proofs
public import Frontier.RudolphLive8.Proofs
public import Frontier.RudolphUnion9.Proofs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
open Set Filter Topology
open scoped NNReal OnePoint
open Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8
  Frontier.RudolphCaps5Glue Frontier.RudolphLabels9
open Frontier.RudolphPlaced9 (Globe)
namespace Frontier.RudolphAngle10A

/-- Correct the power on a full two-dimensional neighborhood of one,
while preserving the other finite branch value. -/
abbrev Straight_Stmt : Prop :=
  ∀ {m : ℕ}, 0 < m → ∃ h : ℂ ≃ₜ ℂ, h 0 = 0 ∧
    ∀ᶠ z in 𝓝 (1:ℂ), h (z^m) = z

/-- A sphere cover with a specified literal rotation at every marked site. -/
abbrev Spin_Stmt : Prop :=
  ∀ {m : ℕ}, 0 < m → ∃ (F : C(R,R)) (y : Fin m → ℂ),
    Cover F (Homeomorph.refl _) ∧ F ↑(0:ℂ) = ↑(0:ℂ) ∧ F ∞ = ∞ ∧
    Function.Injective y ∧ ∀ j, y j ^ m = 1 ∧
      ∀ᶠ z : ℂ in 𝓝 (y j), F ↑z = ↑(z / y j)

/-- The true incoming seams are used with their original parameters.
The action on this filled connector is the identity. -/
abbrev Cap_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {S : Set Y} [CompactSpace ↥S]
    {m : ℕ} {l : Fin m → C(Circle,Y)} {γ : Fin m → C(Circle,↥S)},
    0 < m → Globe S l → (∀ j z, (γ j z).val = l j z) →
    ∃ F : C(Space γ,OnePoint ℂ), Cover F (Homeomorph.refl _) ∧
      ∀ j, Germ F .one (disk γ j)

end Frontier.RudolphAngle10A
end
