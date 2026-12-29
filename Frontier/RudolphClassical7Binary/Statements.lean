module

public import Frontier.RudolphClassical7Shrink.Proofs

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
open Frontier.RudolphClassical7Local Frontier.RudolphClassical7Track Frontier.RudolphClassical7Port Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
namespace Frontier.RudolphClassical7Binary

def rot (x : ℂ) (a : Loop) (z : ℂ) : E := conj x • a (x*z)

def Plus (a b c : Loop) : Prop :=
  Knot a ∧ Knot b ∧ Knot c ∧
    ∃ x y z, Isotopic a x ∧ Isotopic b y ∧ Splice x y z ∧ Isotopic z c

abbrev Rotate_Stmt : Prop :=
  ∀ x ∈ circle1, ∀ {k}, Knot k → Knot (rot x k) ∧ Track k (rot x k)

abbrev Splice_Stmt : Prop :=
  ∀ {a a' b b' c c'}, Splice a b c → Splice a' b' c' →
    Isotopic a a' → Isotopic b b' → Isotopic c c'

abbrev Laws_Stmt : Prop :=
  (∀ {a b}, Knot a → Knot b → ∃ c, Plus a b c) ∧
  (∀ {a b c}, Plus a b c → Plus b a c) ∧
  (∀ {a}, Knot a → Plus a standard a) ∧
  (∀ {a a' b b' c c'}, Plus a b c → Plus a' b' c' →
    Isotopic a a' → Isotopic b b' → Isotopic c c')

end Frontier.RudolphClassical7Binary
end

