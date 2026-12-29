module

public import Frontier.RudolphZZZTransport.Statements
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphWedge
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
noncomputable section

abbrev Form (E : Type) [AddCommGroup E] (p : ℕ) := (E →+ ZMod p) → (E →+ ZMod p) → ZMod p
variable {E : Type} [AddCommGroup E] {p : ℕ} [Fact p.Prime] [Module (ZMod p) E]

/-- Project each simple wedge as an alternating form on the full dual.
M is the stride and s the number of terms, including j = 0. -/
def avg (T : E ≃ₗ[ZMod p] E) (M s : ℕ) (x y : E) : Form E p := fun f g =>
  (s : ZMod p)⁻¹ * ∑ j ∈ Finset.range s,
    (f ((T^(M*j)) x) * g ((T^(M*j)) y) - f ((T^(M*j)) y) * g ((T^(M*j)) x))

def center (T : E ≃ₗ[ZMod p] E) (M s : ℕ) :=
  Submodule.span (ZMod p) (Set.range (fun z : E × E => avg T M s z.1 z.2))

abbrev Central_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Finite E] (p M s : ℕ) [Fact p.Prime] [Module (ZMod p) E]
    (T : E ≃ₗ[ZMod p] E), (2 : ZMod p) ≠ 0 → (s : ZMod p) ≠ 0 → T^(M*s) = 1 →
    let C := center T M s
    ∃ (U : C ≃ₗ[ZMod p] C) (B : E →+ E →+ C),
      U^M = 1 ∧ (∀ x, B x x = 0) ∧ (∀ x y, B (T x) (T y) = U (B x y)) ∧
      Function.Surjective (wedges B) ∧
      (∀ x y, (B x y).val = (2 : ZMod p)⁻¹ • avg T M s x y) ∧
      ∀ l, (wedges B l).val = (l.map fun z => avg T M s z.1 z.2).sum

/-- The input on the cyclic kernel consists of an equivariant abelian
quotient and a return period. The alternating coordinate is constructed
inside the functions on the dual, with an exact formula on all based words. -/
abbrev Lift_Stmt : Prop :=
  ∀ (xs : List Loop) (k d : Loop), HasSum xs k → Disk k d →
    ∀ x ∈ rim d, ∀ (t : Path x x), (∀ u, t u ∈ rim d) → Integral t →
    ∃ (deg : Travel x →+ ℤ) (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
      (m : Meridian deg (cls t)), Regular deg Z ∧ IsPathConnected (Z.proj ⁻¹' rim d) ∧
    ∀ {E : Type} [AddCommGroup E] [Finite E] (p n s : ℕ) [Fact p.Prime] [Module (ZMod p) E]
      (T : E ≃ₗ[ZMod p] E) (α : deg.ker →+ E),
      (2 : ZMod p) ≠ 0 → (s : ZMod p) ≠ 0 → T^(p^n*s) = 1 →
      Function.Surjective α → (∀ g, α (rotate deg (cls t) g) = T (α g)) →
      let C := center T (p^n) s
      ∃ (U : C ≃ₗ[ZMod p] C) (B : E →+ E →+ C)
        (H : Refinement deg (cls t) Z (action deg T) (action deg U) (α ∘ strip m) B),
        let _ := H.add
        let _ := H.top
        U^(p^n) = 1 ∧ (∀ u v, (B u v).val = (2 : ZMod p)⁻¹ • avg T (p^n) s u v) ∧
        (∀ g : H.l.ker, p • g = 0) ∧ EndLaw H.W H.l (rim d) ∧
        (∀ z, Nat.card (RudolphTower.forget Z H.W H.l ⁻¹' {z}) = Nat.card E * Nat.card C) ∧
        (∀ y ∈ H.W.proj ⁻¹' rim d, ∀ z ∈ Z.proj ⁻¹' rim d,
          ∃ w, RudolphTower.forget Z H.W H.l w = z ∧ JoinedIn (H.W.proj ⁻¹' rim d) y w) ∧
        ∀ l, based deg l → ∃ e : deg (word l) = 0,
          let v := H.e ⟨H.π (word l),(H.over _).trans e⟩
          v.1 = 0 ∧ v.2.val =
            ((ab (α ∘ strip m) l).map fun z => avg T (p^n) s z.1 z.2).sum

end
end Frontier.RudolphWedge
