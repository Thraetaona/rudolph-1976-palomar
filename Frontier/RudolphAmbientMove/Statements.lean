module

public import Frontier.RudolphAmbientPatch.Proofs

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

namespace Frontier.RudolphAmbientMove

abbrev Timed := ℝ × E → E
abbrev J := Icc (0:ℝ) 1

/-- Both directions are smooth on a neighborhood of each time and ball point.
The inverse laws and the radius identity hold there as ambient identities. -/
def Side (F G : Timed) (t : ℝ) : Prop :=
  ∀ x ∈ ball4, ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞ F p ∧
    radiusSq (F p) = radiusSq p.2 ∧ G (p.1,F p) = p.2

def Frame (F G : Timed) : Prop := ∀ t, Side F G t ∧ Side G F t

def Move (F G : Timed) : Prop := Frame F G ∧ ∀ x ∈ ball4, F (0,x) = x

/-- Use time as one coordinate and invert jointly on the entire closed ball. -/
abbrev Window_Stmt : Prop :=
  ∀ t (F : Timed), (∀ x, F (t,x) = x) →
    (∀ x ∈ ball4, ∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞ F p ∧ radiusSq (F p) = radiusSq p.2) →
    ∃ G : Timed, ∀ᶠ u in 𝓝 t, Side F G u ∧ Side G F u

/-- Local lift of a given knot track, with globally smooth time parameter. -/
abbrev Lift_Stmt : Prop :=
  ∀ H : ℝ × ℂ → E, SmoothNear (J ×ˢ circle1) H →
    (∀ t ∈ J, Knot (fun z => H (t,z))) →
    ∀ t ∈ J, ∃ F G, Frame F G ∧ (∀ x ∈ ball4, F (t,x) = x) ∧
      ∀ᶠ s in 𝓝 t, s ∈ J → ∀ z ∈ circle1, F (s,H (t,z)) = H (s,z)

end Frontier.RudolphAmbientMove
end
