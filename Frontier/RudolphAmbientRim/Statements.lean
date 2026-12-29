module

public import Frontier.RudolphAmbientTransport.Proofs
public import Frontier.RudolphCapPage.Statements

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

namespace Frontier.RudolphAmbientRim
open Frontier.RudolphAmbient Frontier.RudolphAmbientMove Frontier.RudolphAmbientTransport
  Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing Frontier.RudolphTube
  Frontier.RudolphCapPage Frontier.RudolphFlight Frontier.RudolphPhase

variable {e e' : OpenPartialHomeomorph E E} {a : ℝ}

/-- Conjugate the entire real-time motion, in both normal orientations. -/
def Back (h : ↥(outer e a) ≃ₜ ↥(outer e' a)) : Prop :=
  ∀ {s : Bool} {φ : C(↥(outer e' a),Circle)} {M : Motion ↥(outer e' a)}, Matches s φ M →
    ∃ N : Motion ↥(outer e a), Matches s (φ.comp ⟨h,h.continuous⟩) N ∧
      ∀ t x, h (N.go (t,x)) = M.go (t,h x)

/-- The actual ambient map carries the whole marked attaching torus. -/
def MatchAt (f g : E → E) (e e' : OpenPartialHomeomorph E E) (a : ℝ) : Prop :=
  Identifies f g (exterior e a) (exterior e' a) ∧
  ∃ h : ↥(outer e a) ≃ₜ ↥(outer e' a),
    (∀ x, (h x).val = f x.val) ∧ (∀ y, (h.symm y).val = g y.val) ∧
    (∀ x (p : Solid), p.1.val ∈ circle1 →
      (x.val = e (coord a true p) ↔ (h x).val = e' (coord a true p))) ∧
    Back h ∧ Back h.symm

abbrev Tube_Stmt : Prop :=
  ∀ {F G : Timed}, Frame F G → ∀ t : ℝ,
    ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r : ℝ}, Tube d e r →
    ∃ e' : OpenPartialHomeomorph E E, Tube (atTime F t ∘ d) e' r ∧
      (⇑e') = atTime F t ∘ (⇑e) ∧ ∀ a : ℝ, 0 < a → a < r →
        MatchAt (atTime F t) (atTime G t) e e' a

/-- One motion for all compatible slice disks, tubes and radii. -/
abbrev Change_Stmt : Prop :=
  ∀ k l, Knot k → Isotopic k l → ∃ F G, Move F G ∧ RudolphAmbient.Carries F k l ∧
    Preserves F G k l ∧
    ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r : ℝ}, Disk k d → Tube d e r →
      ∃ e' : OpenPartialHomeomorph E E, Tube (atTime F 1 ∘ d) e' r ∧
        (⇑e') = atTime F 1 ∘ (⇑e) ∧ ∀ a : ℝ, 0 < a → a < r →
          MatchAt (atTime F 1) (atTime G 1) e e' a

end Frontier.RudolphAmbientRim
end
