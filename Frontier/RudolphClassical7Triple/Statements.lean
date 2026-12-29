module

public import Frontier.RudolphClassical7Corner.Proofs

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Corner
namespace Frontier.RudolphClassical7Triple

def Matched (a b c : Loop) : Prop :=
  Plus a b (sumLoop a b) ∧ Plus b c (sumLoop b c) ∧
  Plus (sumLoop a b) c (sumLoop (sumLoop a b) c) ∧
  Plus a (sumLoop b c) (sumLoop (sumLoop a b) c)

abbrev Matching_Stmt : Prop :=
  ∀ {a b c}, Knot a → Knot b → Knot c →
    ∃ x y z, Isotopic a x ∧ Isotopic b y ∧ Isotopic c z ∧ Matched x y z

abbrev Associative_Stmt : Prop :=
  ∀ {a b c ab bc u v}, Plus a b ab → Plus b c bc →
    Plus ab c u → Plus a bc v → Isotopic u v

end Frontier.RudolphClassical7Triple
end

