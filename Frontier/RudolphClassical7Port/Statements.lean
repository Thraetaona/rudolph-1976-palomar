module

public import Frontier.RudolphClassical7Track.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track
namespace Frontier.RudolphClassical7Port

def Window (F : ℝ × E → E) (U : Set E) : Prop :=
  ∀ t ∈ J, InjOn (fun x => F (t,x)) U ∧
    ∀ x ∈ U, (∀ᶠ p in 𝓝 (t,x), ContDiffAt ℝ ∞ F p) ∧
      Function.Injective (fderiv ℝ (fun y => F (t,y)) x) ∧
      (x ∈ sphere3 → F (t,x) ∈ sphere3)

def Port (H : Family) (F : ℝ × E → E) (U : Set E) : Prop :=
  Window F U ∧ ∀ t ∈ J, ∀ x ∈ U, ∀ y ∈ circle1,
    F (t,x) = H (t,y) → x = standard y

abbrev Window_Stmt : Prop :=
  ∀ {H}, Run H → ∀ z ∈ circle1, ∀ {w}, (∀ t ∈ J, At (fiber H t) w z) →
    ∃ U ∈ 𝓝 (standard z), Window (tube H w) U

abbrev Port_Stmt : Prop :=
  ∀ {H}, Run H → ∀ z ∈ circle1, ∀ {w}, (∀ t ∈ J, At (fiber H t) w z) →
    ∃ U, IsOpen U ∧ standard z ∈ U ∧ Port H (tube H w) U

end Frontier.RudolphClassical7Port
end

