module

public import Frontier.RudolphHeight.Statements
public import Frontier.RudolphZZZZZApply.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHeightBoundary
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]

/-- The detector uses h with decreasing sign. The manuscript uses -h. -/
def Both (W : FiberBundleCore X X G) (l : G →+ ℤ) (h : W.TotalSpace → ℝ) : Prop :=
  Good W l h ∧ Good W (-l) (-h)

/-- Prescribe the manuscript sign on the entire inverse image of a subset.
The values of f off that inverse image are irrelevant. -/
def Prescribed (Z : FiberBundleCore X X ℤ) (A : Set X) (f : Z.TotalSpace → ℝ) : Prop :=
  ContinuousOn f (Z.proj ⁻¹' A) ∧ ∀ n y, Z.proj y ∈ A →
    f (RudolphSpace.deck Z n y) = f y + (n : ℝ)

abbrev Extend_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {x : X} {deg : Travel x →+ ℤ} (Z : FiberBundleCore X X ℤ), Regular deg Z →
    ∀ (A : Set X), IsClosed A → ∀ f, Prescribed Z A f →
    ∃ h, Both Z (AddMonoidHom.id ℤ) h ∧ Set.EqOn (-h) f (Z.proj ⁻¹' A)

/-- Same hypotheses and witnesses as the disk covering theorem. The initial height is
unconditional on any boundary choice. The adjusted one works for every subsequent prime. -/
abbrev HeightCover_Stmt : Prop :=
  ∀ (xs : List Loop) (k d : Loop), HasSum xs k → Disk k d →
    ∀ x ∈ rim d, ∀ [AddGroup.FG (Travel x)] (t : Path x x), (∀ u, t u ∈ rim d) → Integral t →
    ∃ (deg : Travel x →+ ℤ) (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
      (m : Meridian deg (cls t)), Regular deg Z ∧ IsPathConnected (Z.proj ⁻¹' rim d) ∧
    ∃ h₀, Both Z (AddMonoidHom.id ℤ) h₀ ∧
    ∀ (A : Set ↥(complement d)), IsClosed A → ∀ f, Prescribed Z A f →
    ∃ h, Both Z (AddMonoidHom.id ℤ) h ∧ Set.EqOn (-h) f (Z.proj ⁻¹' A) ∧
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
        Both H.W H.l (h ∘ RudolphTower.forget Z H.W H.l) ∧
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
end Frontier.RudolphHeightBoundary
