module

public import Frontier.RudolphZZZRim.Statements
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTransport
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary

noncomputable section
variable {P A : Type} [AddGroup P] [AddCommGroup A] {p : ℕ} [Module (ZMod p) A]

def rotate (deg : P →+ ℤ) (t : P) (g : deg.ker) : deg.ker :=
  ⟨t+g.val-t,show deg (t+g.val-t) = 0 by
    rw [map_sub,map_add,show deg g.val = 0 from g.property,add_zero,sub_self]⟩

def strip {deg : P →+ ℤ} {t : P} (m : Meridian deg t) (g : P) : deg.ker :=
  ⟨g-(deg g) • t,show deg (g-(deg g) • t) = 0 by rw [map_sub,map_zsmul,m.one]; simp⟩

def action (deg : P →+ ℤ) (T : A ≃ₗ[ZMod p] A) : Action P A where
  act g := (T ^ deg g).toLinearMap.toAddMonoidHom
  zero a := by rw [map_zero,zpow_zero]; rfl
  law g h a := by rw [map_add,zpow_add]; rfl

def diff (T : A ≃ₗ[ZMod p] A) : AddMonoid.End A :=
  (T.toLinearMap - 1).toAddMonoidHom

abbrev Filter_Stmt : Prop :=
  ∀ {P V : Type} [AddGroup P] [AddCommGroup V] (deg : P →+ ℤ) (p n : ℕ)
    [Fact p.Prime] [Module (ZMod p) V] (U : V ≃ₗ[ZMod p] V), U^(p^n) = 1 →
    Filtered (action deg U) (diff U) (p^n)

abbrev Crossed_Stmt : Prop :=
  ∀ {P E V : Type} [AddGroup P] [AddCommGroup E] [AddCommGroup V]
    {deg : P →+ ℤ} {t : P} (m : Meridian deg t) (p : ℕ)
    [Module (ZMod p) E] [Module (ZMod p) V]
    (T : E ≃ₗ[ZMod p] E) (U : V ≃ₗ[ZMod p] V)
    (α : deg.ker →+ E) (B : E →+ E →+ V),
    (∀ g, α (rotate deg t g) = T (α g)) →
    (∀ a, B a a = 0) → (∀ a b, B (T a) (T b) = U (B a b)) →
    HalfData deg t (action deg T) (action deg U) (α ∘ strip m) B

/-- A single equivariant abelian quotient on the cyclic kernel, with one
alternating bracket and its actions. Neither a lift nor a filtration is assumed. -/
abbrev Cover_Stmt : Prop :=
  ∀ (xs : List Loop) (k d : Loop), HasSum xs k → Disk k d →
    ∀ x ∈ rim d, ∀ (t : Path x x), (∀ u, t u ∈ rim d) → Integral t →
    ∃ (deg : Travel x →+ ℤ) (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
      (m : Meridian deg (cls t)), Regular deg Z ∧ IsPathConnected (Z.proj ⁻¹' rim d) ∧
    ∀ {E V : Type} [AddCommGroup E] [AddCommGroup V] [Finite E] [Finite V]
      (p n : ℕ) [Fact p.Prime] [Module (ZMod p) E] [Module (ZMod p) V]
      (T : E ≃ₗ[ZMod p] E) (U : V ≃ₗ[ZMod p] V) (α : deg.ker →+ E) (B : E →+ E →+ V),
      U^(p^n) = 1 → Function.Surjective α → (∀ g, α (rotate deg (cls t) g) = T (α g)) →
      (∀ a, B a a = 0) → (∀ a b, B (T a) (T b) = U (B a b)) →
      Function.Surjective (wedges B) →
      ∃ H : Refinement deg (cls t) Z (action deg T) (action deg U) (α ∘ strip m) B,
        let _ := H.add
        let _ := H.top
        (∀ g : H.l.ker, p • g = 0) ∧ EndLaw H.W H.l (rim d) ∧
        (∀ z, Nat.card (RudolphTower.forget Z H.W H.l ⁻¹' {z}) = Nat.card E * Nat.card V) ∧
        ∀ y ∈ H.W.proj ⁻¹' rim d, ∀ z ∈ Z.proj ⁻¹' rim d,
          ∃ w, RudolphTower.forget Z H.W H.l w = z ∧ JoinedIn (H.W.proj ⁻¹' rim d) y w

end
end Frontier.RudolphTransport
