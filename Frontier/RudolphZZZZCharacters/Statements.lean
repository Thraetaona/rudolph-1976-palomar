module

public import Frontier.RudolphZZZWedge.Statements
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCharacters
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge

noncomputable section

def evaluate (G : Type) [AddGroup G] (p : ℕ) : G →+ ((G →+ ZMod p) → ZMod p) :=
  AddMonoidHom.mk' (fun g χ => χ g) (by intro g h; funext χ; exact map_add χ g h)

def values (G : Type) [AddGroup G] (p : ℕ) :=
  AddSubgroup.toZModSubmodule p (evaluate G p).range

def abelian (G : Type) [AddGroup G] (p : ℕ) : G →+ values G p :=
  AddMonoidHom.mk' (fun g => ⟨evaluate G p g,⟨g,rfl⟩⟩)
    (fun g h => Subtype.ext (map_add (evaluate G p) g h))

abbrev Universal_Stmt : Prop :=
  ∀ (G : Type) [AddGroup G] (p : ℕ), Function.Surjective (abelian G p) ∧
    ∀ (E : Type) [AddCommGroup E] [Module (ZMod p) E] (f : G →+ E),
      (∀ u v : E, (∀ χ : E →+ ZMod p, χ u = χ v) → u = v) →
      ∃! F : values G p →ₗ[ZMod p] E, ∀ g, F (abelian G p g) = f g

abbrev Period_Stmt : Prop :=
  ∀ {P : Type} [AddGroup P] (deg : P →+ ℤ) (t : P) (p S : ℕ) [Fact p.Prime]
    [Finite (deg.ker →+ ZMod p)], (S : ZMod p) ≠ 0 →
    ∃ (T : values deg.ker p ≃ₗ[ZMod p] values deg.ker p) (r s : ℕ),
      (∀ g, abelian _ p (rotate deg t g) = T (abelian _ p g)) ∧
      S ∣ s ∧ (s : ZMod p) ≠ 0 ∧ T^(p^(2*r+1)*s) = 1

/-- Apart from a rim loop with the integral homology of a circle, this
requires only finiteness of the mod-p characters of the cyclic kernel.
There is no input form, abelian quotient, action, filtration or return period. -/
abbrev Actual_Stmt : Prop :=
  ∀ (xs : List Loop) (k d : Loop), HasSum xs k → Disk k d →
    ∀ x ∈ rim d, ∀ (t : Path x x), (∀ u, t u ∈ rim d) → Integral t →
    ∃ (deg : Travel x →+ ℤ) (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
      (m : Meridian deg (cls t)), Regular deg Z ∧ IsPathConnected (Z.proj ⁻¹' rim d) ∧
    ∀ (p S : ℕ) [Fact p.Prime] [Finite (deg.ker →+ ZMod p)],
      (2 : ZMod p) ≠ 0 → (S : ZMod p) ≠ 0 →
      let E := values deg.ker p
      let α := abelian deg.ker p
      ∃ (T : E ≃ₗ[ZMod p] E) (r s : ℕ),
        let M := p^(2*r+1)
        let C := center T M s
        (∀ g, α (rotate deg (cls t) g) = T (α g)) ∧ S ∣ s ∧ (s : ZMod p) ≠ 0 ∧ T^(M*s) = 1 ∧
      ∃ (U : C ≃ₗ[ZMod p] C) (B : E →+ E →+ C)
        (H : Refinement deg (cls t) Z (action deg T) (action deg U) (α ∘ strip m) B),
        let _ := H.add
        let _ := H.top
        U^M = 1 ∧ (∀ u v, (B u v).val = (2 : ZMod p)⁻¹ • avg T M s u v) ∧
        (∀ g : H.l.ker, p • g = 0) ∧ EndLaw H.W H.l (rim d) ∧
        (∀ z, Nat.card (RudolphTower.forget Z H.W H.l ⁻¹' {z}) = Nat.card E * Nat.card C) ∧
        (∀ y ∈ H.W.proj ⁻¹' rim d, ∀ z ∈ Z.proj ⁻¹' rim d,
          ∃ w, RudolphTower.forget Z H.W H.l w = z ∧ JoinedIn (H.W.proj ⁻¹' rim d) y w) ∧
        ∀ l, based deg l → ∃ e : deg (word l) = 0,
          let v := H.e ⟨H.π (word l),(H.over _).trans e⟩
          v.1 = 0 ∧ v.2.val =
            ((ab (α ∘ strip m) l).map fun z => avg T M s z.1 z.2).sum

end
end Frontier.RudolphCharacters
