module

public import Frontier.RudolphClassical7Triple.Proofs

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Corner Frontier.RudolphClassical7Triple
namespace Frontier.RudolphClassical7Mirror

def echo (k : Loop) (z : ℂ) : E := (conj (k (conj z)).1,(k (conj z)).2)

def turnIm (t : ℝ) (x : E) : E :=
  (⟨x.1.re,Real.cos t*x.1.im - Real.sin t*x.2.im⟩,
   ⟨x.2.re,Real.sin t*x.1.im + Real.cos t*x.2.im⟩)

abbrev Rotate_Stmt : Prop :=
  ∀ {k}, Knot k → Knot (echo k) ∧ Track (inverse k) (echo k)

abbrev Half_Stmt : Prop :=
  ∀ {k}, Upper k → Lower (echo k) ∧ Splice k (echo k) (sumLoop k (echo k))

end Frontier.RudolphClassical7Mirror
end

