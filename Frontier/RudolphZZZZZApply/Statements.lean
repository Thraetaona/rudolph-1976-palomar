module

public import Frontier.RudolphZZZZCharacters.Statements
public import Frontier.RudolphGen.Statements
public import Frontier.RudolphZZShift.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphApply
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters
noncomputable section

variable {P : Type} [AddGroup P]

def orbit (deg : P →+ ℤ) (t : P) (z : ℤ) : deg.ker →+ deg.ker :=
  AddMonoidHom.mk' (rotate deg (z • t)) (by
    intro a b
    apply Subtype.ext
    change z • t + (a.val+b.val) - z • t =
      (z • t + a.val - z • t) + (z • t + b.val - z • t)
    simp only [sub_eq_add_neg,add_assoc,neg_add_cancel_left])

abbrev Finite_Stmt : Prop :=
  ∀ {P W : Type} [AddGroup P] [AddGroup.FG P] [AddCommGroup W] [Finite W]
    (deg : P →+ ℤ) (t : P), Meridian deg t → Finite (deg.ker →+ W)

/-- All odd prime characteristics and every prescribed nonzero residue S.
The only exterior hypotheses beyond the given disk and base loop are
integral H₁ and H₂ and finite generation of the original fundamental group. -/
abbrev Cover_Stmt : Prop :=
  ∀ (xs : List Loop) (k d : Loop), HasSum xs k → Disk k d →
    ∀ x ∈ rim d, ∀ [AddGroup.FG (Travel x)] (t : Path x x), (∀ u, t u ∈ rim d) → Integral t →
    ∃ (deg : Travel x →+ ℤ) (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
      (m : Meridian deg (cls t)), Regular deg Z ∧ IsPathConnected (Z.proj ⁻¹' rim d) ∧
    ∀ (p S : ℕ) [Fact p.Prime],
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
end Frontier.RudolphApply
