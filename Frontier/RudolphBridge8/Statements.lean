module

public import Frontier.RudolphFold8.Proofs
public import Frontier.RudolphTiles8Sphere.Proofs
public import Frontier.RudolphMesh8.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphBridge8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphStar8 Frontier.RudolphGluing8
variable {ι : Type}

open Frontier.RudolphTiles8Lift Frontier.RudolphTiles8Pair Frontier.RudolphColour8
variable {Y : Type} [TopologicalSpace Y] {f : C(X,Y)} {h : C(Y,Δ2)} {d e : Tri Y}
  {p n : ι → Tri X} {A B : Equiv.Perm ι}

open scoped OnePoint
open Frontier.RudolphFold8 Frontier.RudolphTiles8Sphere

def Cover (f : C(X,OnePoint ℂ)) (w : X ≃ₜ X) :=
  Function.Surjective f ∧ (∀ y, (f ⁻¹' {y}).Finite) ∧
  IsCoveringMapOn f ordinary ∧ (∀ x, f (w x) = f x)

def Mosaic (f : C(X,OnePoint ℂ)) (w : X ≃ₜ X) (A B u : Equiv.Perm ι) (p n : ι → Tri X) :=
  Nonempty (Stars A B p) ∧ Both A B p n ∧ Commute A u ∧ Commute B u ∧
    (∀ i, (⟨w,w.continuous⟩ : C(X,X)).comp (p i) = p (u.symm i)) ∧
    (∀ i, (⟨w,w.continuous⟩ : C(X,X)).comp (n i) = n (u.symm i)) ∧
    ∃ (d e : Tri R) (h : C(R,Δ2)), Fold d e h ∧ Faces f d p ∧ Faces f e n ∧
      h ((0:ℂ):R) = zeroV ∧ h ((1:ℂ):R) = oneV ∧ h (∞ : R) = infV ∧
      (∀ z : ℂ, 0 ≤ z.im → (z:R) = d (h z)) ∧ (∀ z : ℂ, z.im ≤ 0 → (z:R) = e (h z))

abbrev Bridge_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {f : C(X,OnePoint ℂ)} {w : X ≃ₜ X}, Cover f w →
    ∃ (ι : Type) (_ : Fintype ι) (A B u : Equiv.Perm ι) (p n : ι → Tri X), Mosaic f w A B u p n

abbrev Cycle_Stmt : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] [Fintype ι] {A B : Equiv.Perm ι} {p n : ι → Tri X},
    Both A B p n → boundary2 (RudolphTile8.cycle p n) = 0

end Frontier.RudolphBridge8
end
