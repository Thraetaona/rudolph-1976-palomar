module

public import Frontier.RudolphAvoid.Proofs
public import Frontier.RudolphSqueeze.Proofs
public import Frontier.RudolphOuter.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSlit
open Frontier.RudolphSmooth Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphTube Frontier.RudolphDiskExterior Frontier.RudolphCapPage
  Frontier.RudolphDiskGluing Frontier.RudolphCapCycle Set
open scoped unitInterval
noncomputable section

variable {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}
  {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)} {s : Bool}

def place (φ : C(↥(outer e a),Circle)) : C(↥(page φ),↥sphere3) :=
  ⟨fun y => ⟨y.val.val,y.val.property.1⟩,by fun_prop⟩

/-- Follow a path in the exterior at constant phase, allowing a time
correction at the terminal point. -/
abbrev Correct_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} (φ : C(↥A,Circle)) (F : Motion ↥A),
    Advances φ F → ∀ x y : ↥A, Joined x y →
      ∃ t : ℝ, JoinedIn (φ ⁻¹' {φ x}) x (F.go (t,y))

abbrev Reach_Stmt : Prop :=
  ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}
    {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)} {s : Bool},
    Tube d e r → 0 < a → a < r → Matches s φ F → PathConnectedSpace ↥(outer e a) →
      IsPathConnected (range (place φ))ᶜ

abbrev Uncapped_Stmt : Prop :=
  ∀ {xs : List Loop} {k d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}
    {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)} {s : Bool},
    HasSum xs k → Disk k d → Tube d e r → 0 < a → a < r → Matches s φ F →
      Vanish ↥(page φ)

end
end Frontier.RudolphSlit
