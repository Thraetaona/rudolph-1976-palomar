module

public import Frontier.RudolphZZTower.Statements
public import Frontier.RudolphZZZCochainCover.Statements
public import Frontier.RudolphSmoothBoundary.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRim
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphLift
  Frontier.RudolphZHolonomy Frontier.RudolphSpace Frontier.RudolphTower
  Frontier.RudolphCochainCover Frontier.RudolphCochainEnds Frontier.RudolphSmoothBoundary
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
def level (W : FiberBundleCore X X G) (l : G →+ ℤ) (y : W.TotalSpace) := l y.snd

/-- Every simplex in the full inverse image of A is discarded. The
integer level is evaluated on the initial vertex of each other simplex.
The height need not be proper for this statement about ordinary cochains. -/
def EndLaw (W : FiberBundleCore X X G) (l : G →+ ℤ) (A : Set X) : Prop :=
  let U := W.proj ⁻¹' A
  ∀ (k : Type) [Field k] [FiniteDimensional k (Homology (rel2 k U) (rel3 k U))],
    ∀ z : Cochains k (RudolphCochainCover.Rel U Δ2), (∀ c, z (rel3 k U c) = 0) →
      (z ∈ side k (height (level W l)) ∨ z ∈ side k (-height (level W l))) →
      ∃ g : Cochains k (RudolphCochainCover.Rel U I), z = g.comp (rel2 k U)

abbrev Ends_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {π : Travel x →+ G} (W : FiberBundleCore X X G) (l : G →+ ℤ),
    Regular π W → ∀ v : G, l v = 1 → ∀ A : Set X, EndLaw W l A

abbrev Rim_Stmt : Prop :=
  ∀ (xs : List Loop) (k d : Loop), HasSum xs k → Disk k d →
    ∀ x ∈ rim d, ∀ (t : Path x x), (∀ u, t u ∈ rim d) → Integral t →
    ∃ (deg : Travel x →+ ℤ) (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ),
      Meridian deg (cls t) ∧ Regular deg Z ∧ IsPathConnected (Z.proj ⁻¹' rim d) ∧
      EndLaw Z (AddMonoidHom.id ℤ) (rim d) ∧
      ∀ {E V : Type} [AddCommGroup E] [AddCommGroup V] [Finite E] [Finite V]
        (R : Action (Travel x) E) (U : Action (Travel x) V)
        (δ : AddMonoid.End V) (n : ℕ) (a : Travel x → E) (B : E →+ E →+ V),
        Filtered U δ n → HalfData deg (cls t) R U a B →
        (∀ u, ∃ g, deg g = 0 ∧ a g = u) → Function.Surjective (wedges B) →
        ∃ H : Refinement deg (cls t) Z R U a B,
          let _ := H.add
          let _ := H.top
          EndLaw H.W H.l (rim d) ∧
          (∀ z, Nat.card (RudolphTower.forget Z H.W H.l ⁻¹' {z}) = Nat.card E * Nat.card V) ∧
          ∀ y ∈ H.W.proj ⁻¹' rim d, ∀ z ∈ Z.proj ⁻¹' rim d,
            ∃ w, RudolphTower.forget Z H.W H.l w = z ∧ JoinedIn (H.W.proj ⁻¹' rim d) y w

end
end Frontier.RudolphRim
