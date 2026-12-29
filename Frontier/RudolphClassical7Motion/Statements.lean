module

public import Frontier.RudolphAmbientOriented.Proofs
public import Frontier.RudolphSplice5Derivative.Proofs
public import Frontier.RudolphClassical6Shell.Proofs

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
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell
namespace Frontier.RudolphClassical7Motion

def Face (f g : E → E) :=
  MapsTo f ball4 ball4 ∧
  (∀ x ∈ ball4, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ g (f y) = y) ∧
  EqOn f id sphere3

def Pair (f g : E → E) := Face f g ∧ Face g f

abbrev Shift_Stmt : Prop :=
  ∀ (t : ℝ) (F : ℝ × E → E), ContDiff ℝ ∞ F → (∀ x, F (t,x) = x) →
    (∀ s, ∀ x ∈ sphere3, F (s,x) = x) →
    ∀ᶠ u in 𝓝 t, ∃ g, Pair (fun x => F (u,x)) g

abbrev Disk_Stmt : Prop :=
  ∀ {f g}, Pair f g → ∀ k d, Disk k d → Disk k (f ∘ d)

end Frontier.RudolphClassical7Motion
end

