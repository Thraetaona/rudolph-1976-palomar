module

public import Frontier.RudolphZZSpace.Statements
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTower
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphLift
  Frontier.RudolphZHolonomy Frontier.RudolphSpace
noncomputable section

variable {X L A C : Type} [TopologicalSpace X] [AddGroup L] [TopologicalSpace L]
  [AddCommGroup A] [AddCommGroup C]

def forget (Z : FiberBundleCore X X ℤ) (W : FiberBundleCore X X L) (l : L →+ ℤ)
    (y : W.TotalSpace) : Z.TotalSpace := ⟨y.proj,l y.snd⟩

def law (B : A →+ A →+ C) (x y : A × C) : A × C :=
  (x.1+y.1,x.2+y.2+B x.1 y.1)

/-- The total quotient acts over the disk complement. The kernel of its
degree acts on the refinement over the cyclic cover, in the indicated
class-two coordinates. No quotient of a boundary group is assumed. -/
structure Refinement {x : X} (deg : Travel x →+ ℤ) (t : Travel x)
    (Z : FiberBundleCore X X ℤ) (R : Action (Travel x) A) (U : Action (Travel x) C)
    (a : Travel x → A) (B : A →+ A →+ C) where
  group : Type
  [add : AddGroup group]
  [top : TopologicalSpace group]
  [discrete : DiscreteTopology group]
  π : Travel x →+ group
  onto : Function.Surjective π
  l : group →+ ℤ
  over : ∀ g, l (π g) = deg g
  W : FiberBundleCore X X group
  reg : Regular π W
  further : IsCoveringMap (forget Z W l)
  sheets : ∀ z, (forget Z W l ⁻¹' {z}) ≃ (A × C)
  e : l.ker ≃ (A × C)
  multiply : ∀ u v, e (u+v) = law B (e u) (e v)
  first : ∀ g (h : deg g = 0), (e ⟨π g,(over g).trans h⟩).1 = a g
  turn : ∀ g (h : deg g = 0) (h' : deg (t+g-t) = 0),
    let v := e ⟨π g,(over g).trans h⟩
    e ⟨π (t+g-t),(over _).trans h'⟩ = (R.act t v.1,U.act t v.2)
  seam : ∀ w, based deg w → ∃ h : deg (word w) = 0,
    e ⟨π (word w),(over _).trans h⟩ = (0,wedges B (ab a w))

abbrev Tower_Stmt : Prop :=
  ∀ (k d : Loop), Disk k d → ∀ (x : ↥(complement d)) (t : Path x x),
    Integral t → ∃ (deg : Travel x →+ ℤ)
      (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ),
      Meridian deg (cls t) ∧ Regular deg Z ∧
      ∀ {E V : Type} [AddCommGroup E] [AddCommGroup V]
        (R : Action (Travel x) E) (U : Action (Travel x) V)
        (δ : AddMonoid.End V) (n : ℕ) (a : Travel x → E) (B : E →+ E →+ V),
        Filtered U δ n → HalfData deg (cls t) R U a B →
        (∀ u, ∃ g, deg g = 0 ∧ a g = u) → Function.Surjective (wedges B) →
        Nonempty (Refinement deg (cls t) Z R U a B)

end
end Frontier.RudolphTower
