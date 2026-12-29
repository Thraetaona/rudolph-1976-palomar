module

public import Frontier.RudolphClassical7Dome.Proofs
public import Frontier.RudolphClassical6Types.Proofs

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Corner Frontier.RudolphClassical7Triple Frontier.RudolphClassical7Mirror Frontier.RudolphClassical7Dome Frontier.RudolphClassical6Shell
namespace Frontier.RudolphClassical7Double

def doubled (k : Loop) := sumLoop k (echo k)

abbrev Disk_Stmt : Prop :=
  ∀ {k}, Upper k → Disk (doubled k) (spanDisk k)

abbrev Double_Stmt : Prop :=
  ∀ {a b c}, Plus a b c → Isotopic (inverse a) b →
    (∃ d, Disk c d) ∧ ToUnknot c

abbrev Sum_Stmt : Prop :=
  ∀ k, Knot k → ∃ c, Plus k (inverse k) c ∧ ToUnknot c

end Frontier.RudolphClassical7Double
end

