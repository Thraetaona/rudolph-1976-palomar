module

public import Frontier.RudolphClassical7Double.Proofs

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
open Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Triple
  Frontier.RudolphClassical7Double Frontier.RudolphClassical6Shell
  Frontier.RudolphAmbientOriented
open scoped Classical
namespace Frontier.RudolphClassical7Monoid

def orientedSetoid : Setoid {k // Knot k} where
  r x y := Isotopic x.val y.val
  iseqv := ⟨fun _ => .refl _,fun h => .symm _ _ h,fun h i => .trans _ _ _ h i⟩

abbrev Orbits := Quotient orientedSetoid

def rep (x : Orbits) : Loop := x.out.val

def cls (k : Loop) : Orbits :=
  if h : Knot k then Quotient.mk _ ⟨k,h⟩ else Quotient.mk _ ⟨standard,standard_knot⟩

def positioned (x y : Orbits) := (laws.1 x.out.property y.out.property).choose

instance : Zero Orbits := ⟨cls standard⟩
instance : Add Orbits := ⟨fun x y => cls (positioned x y)⟩

abbrev Quotient_Stmt : Prop :=
  (∀ {a b}, Knot a → Knot b → (cls a = cls b ↔ Ambient a b)) ∧
  (∀ {a b c}, Knot a → Knot b → Knot c → (cls a + cls b = cls c ↔ Plus a b c))

abbrev Monoid_Stmt : Prop :=
  (∀ x y z : Orbits, x + y + z = x + (y + z)) ∧
  (∀ x y : Orbits, x + y = y + x) ∧ (∀ x : Orbits, x + 0 = x)

abbrev Sums_Stmt : Prop :=
  ∀ {xs ys : List Loop} {k l}, xs.Perm ys → Frontier.RudolphSmooth.HasSum xs k →
    Frontier.RudolphSmooth.HasSum ys l → Isotopic k l ∧ (ToUnknot k ↔ ToUnknot l)

end Frontier.RudolphClassical7Monoid
end

