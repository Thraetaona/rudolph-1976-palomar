module

public import Frontier.RudolphZZSingular.Statements
public import Frontier.RudolphSmooth.Statements
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Subpath

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSpace
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphLift
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G] {b : X}

/-- Left deck action in sheet coordinates. Addition need not commute. -/
def deck (Z : FiberBundleCore X X G) (g : G) (z : Z.TotalSpace) : Z.TotalSpace :=
  ⟨z.proj,@HAdd.hAdd G G G _ g z.snd⟩

/-- Transport a loop by *right* multiplication by its assigned monodromy. -/
def transport (ρ : Travel b →+ G) (p : Path b b) (g : G) : G := g + ρ (cls p)

structure Regular (ρ : Travel b →+ G) (Z : FiberBundleCore X X G) : Prop where
  cover : IsCoveringMap Z.proj
  onto : Function.Surjective Z.proj
  connected : PathConnectedSpace Z.TotalSpace
  acts : ∀ g, Continuous (deck Z g)
  principal : ∀ u v : Z.TotalSpace, u.proj = v.proj → ∃! g, deck Z g u = v
  monodromy : ∀ (p : Path b b) (g : G),
    ∃ q : Path (⟨b,g⟩ : Z.TotalSpace) ⟨b,transport (G := G) ρ p g⟩, ∀ t, Z.proj (q t) = p t

/-- Arbitrary discrete quotients of the fundamental group of the actual complement. -/
abbrev Cover_Stmt : Prop :=
  ∀ (k d : Loop), Disk k d → ∀ (x : ↥(complement d))
    {A : Type} [AddGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (ρ : Travel x →+ A), Function.Surjective ρ →
    ∃ Z : FiberBundleCore ↥(complement d) ↥(complement d) A, Regular ρ Z

/-- On the same space and the same meridian as the singular triangle
calculation. The two integral homology assertions remain explicit. -/
abbrev Cyclic_Stmt : Prop :=
  ∀ (k d : Loop), Disk k d → ∀ (x : ↥(complement d)) (t : Path x x),
    Integral t → ∃ (deg : Travel x →+ ℤ)
      (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ),
      Meridian deg (cls t) ∧ H2Zero (Travel x) ∧ Regular deg Z ∧
      ∀ g : ℤ, ∃ q : Path (⟨x,g⟩ : Z.TotalSpace) ⟨x,g+1⟩, ∀ u, Z.proj (q u) = t u

end
end Frontier.RudolphSpace
