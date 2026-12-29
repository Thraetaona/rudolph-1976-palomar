module

public import Frontier.RudolphAmbient.Proofs
public import Frontier.RudolphZZNeat.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphAmbientTransport
open Frontier.RudolphAmbient Frontier.RudolphAmbientMove Frontier.RudolphZZNeat

/-- The same map on a neighborhood of the ball is a diffeomorphism preserving radius. -/
abbrev Germ_Stmt : Prop :=
  ∀ {F G}, Frame F G → ∀ t : ℝ, ∃ e : OpenPartialHomeomorph E E,
    ball4 ⊆ e.source ∧ ball4 ⊆ e.target ∧ (⇑e) = atTime F t ∧
    EqOn (⇑e.symm) (atTime G t) ball4 ∧
    (∀ x ∈ e.source, radiusSq (e x) = radiusSq x ∧ ContDiffAt ℝ ∞ (⇑e) x ∧
      Function.Injective (fderiv ℝ (⇑e) x)) ∧
    ContDiffOn ℝ ∞ (⇑e.symm) e.target

/-- A homeomorphism with specified ambient formulas in both directions. -/
def Identifies (f g : E → E) (s t : Set E) : Prop :=
  ∃ h : ↥s ≃ₜ ↥t, (∀ x, (h x).val = f x.val) ∧ ∀ y, (h.symm y).val = g y.val

/-- A single endpoint map carries every disk, all exteriors, the prescribed
parametrization on the knot and the radial derivative on the disk. -/
def Preserves (F G : Timed) (k l : Loop) : Prop :=
  let f := atTime F 1
  let g := atTime G 1
  Identifies f g ball4 ball4 ∧ Identifies f g sphere3 sphere3 ∧
  Identifies f g (sphere3 \ k '' circle1) (sphere3 \ l '' circle1) ∧
  ∀ d, Disk k d →
    SmoothNear (J ×ˢ disk2) (fun p => F (p.1,d p.2)) ∧
    (∀ t : ℝ, Disk (atTime F t ∘ k) (atTime F t ∘ d)) ∧
    Disk l (f ∘ d) ∧ Identifies f g (complement d) (complement (f ∘ d)) ∧
    (∀ z ∈ disk2, outward (f ∘ d) z = outward d z) ∧
    (Neat k d ↔ Neat l (f ∘ d))

abbrev Transport_Stmt : Prop :=
  ∀ {k l : Loop} {F G}, Knot k → Move F G → Carries F k l → Preserves F G k l

abbrev Disks_Stmt : Prop :=
  ∀ k l, Knot k → Isotopic k l → ∃ F G, Move F G ∧ Carries F k l ∧ Preserves F G k l

end Frontier.RudolphAmbientTransport
end
