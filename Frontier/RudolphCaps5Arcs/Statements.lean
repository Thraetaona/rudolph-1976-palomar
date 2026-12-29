module

public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphAligned.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Arcs
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {i : C(Y,X)} {a : C(Circle,X)} {p : ℕ}

def piece (i : C(Y,X)) (a : C(Circle,X)) (b : Fiber i a) :=
  pathComponentIn (i ⁻¹' range a) b.val

abbrev Part (i : C(Y,X)) (a : C(Circle,X)) := ↥(range (piece i a))

def winding (p : ℕ) (side : Bool) : ℝ :=
  if side then (p : ℝ) else -(p : ℝ)

def Param (p : ℕ) (side : Bool) (U : Part i a) (g : C(Circle,Y)) : Prop :=
  Function.Injective g ∧ range g = U.val ∧
    ∀ t, i (g (cis t)) = a (cis (winding p side * t))

def Hit (v : Y ≃ₜ Y) (U : Part i a) : Prop :=
  ∃ y ∈ U.val, v y ∈ U.val

abbrev Charts_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {i : C(Y,X)} {a : C(Circle,X)} {p : ℕ} {step : Fiber i a → Fiber i a},
    0 < p → Circles i a p step →
    (∀ y ∈ i ⁻¹' range a, ∃ U : Part i a, y ∈ U.val) ∧
    ∀ (side : Bool) (U : Part i a), ∃ g, Param p side U g

/-- Works for any signed chart of the indicated degree on the component.
The affine fixed set determines the full set of invariant components. -/
abbrev Hits_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {i : C(Y,X)} {a : C(Circle,X)} {v : Y ≃ₜ Y}
    {O : Orbit T Q s} {θ : CentersOf O → ℝ} {side : Bool},
    IsCoveringMap i → Function.Injective a →
    MapsTo v (i ⁻¹' range a) (i ⁻¹' range a) →
    Realizes i a v O (fun x => if side then θ x else -θ x) →
    ∃ e : CentersOf O ≃ {U : Part i a // Hit v U},
      ∀ x g, Param p side (e x).val g → ∀ z, v (g z) = g (cis (θ x) * z)

end
end Frontier.RudolphCaps5Arcs
