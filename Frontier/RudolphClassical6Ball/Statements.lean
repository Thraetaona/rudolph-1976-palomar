module

public import Frontier.RudolphAmbientOriented.Proofs
public import Frontier.RudolphZZNeat.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth Frontier.RudolphZZNeat
noncomputable section

namespace Frontier.RudolphClassical6Ball

/-- Local diffeomorphisms on neighborhoods of the closed ball, relative
to an open neighborhood of the entire sphere. -/
def Side (f g : E → E) : Prop :=
  MapsTo f ball4 ball4 ∧
  (∀ x ∈ ball4, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ g (f y) = y) ∧
  ∀ x ∈ sphere3, f =ᶠ[𝓝 x] id

def Relative (f g : E → E) := Side f g ∧ Side g f

abbrev Shift_Stmt : Prop :=
  ∀ (t : ℝ) (F : ℝ × E → E), ContDiff ℝ ∞ F → (∀ x, F (t,x) = x) →
    (∀ x ∈ sphere3, ∀ᶠ p in 𝓝 (t,x), F p = p.2) →
    ∀ᶠ u in 𝓝 t, ∃ g, Relative (fun x => F (u,x)) g

abbrev Disk_Stmt : Prop :=
  ∀ {f g}, Relative f g → ∀ k d, Neat k d →
    Neat k (f ∘ d) ∧ ∀ z ∈ circle1, (f ∘ d) =ᶠ[𝓝 z] d

end Frontier.RudolphClassical6Ball
end
