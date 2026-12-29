module

public import Frontier.RudolphHeightBoundary.Statements
public import Frontier.RudolphZeroSurgery.Statements
public import Frontier.RudolphFilled.Statements
public import Frontier.RudolphShiftHomology.Statements
public import Frontier.RudolphFlat.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphAllDisks
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
  Frontier.RudolphHeightBoundary Frontier.RudolphTube Frontier.RudolphDiskGluing
  Frontier.RudolphZeroSurgery Frontier.RudolphZZNeat Frontier.RudolphFilled
  Frontier.RudolphShiftHomology Frontier.RudolphCircle
noncomputable section

/-- These are conclusions on actual cyclic and finite covers. K is the compact
disk exterior in the raw complement. The set full is its entire surgery boundary. -/
def Conclusion (d : Loop) (e : OpenPartialHomeomorph E E) (a : ℝ)
    (x : ↥(complement d)) (t : Path x x) : Prop :=
    ∃ (deg : Travel x →+ ℤ) (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
      (m : Meridian deg (cls t)), ∃ reg : Regular deg Z,
    IsPathConnected (Z.proj ⁻¹' K d e a) ∧ IsPathConnected (Z.proj ⁻¹' full d e a) ∧
    IsPathConnected (Z.proj ⁻¹' rim d) ∧
    (∀ c : C₁ Z.TotalSpace, boundary1 c = 0 →
      ∃ v y, boundary1 v = 0 ∧ push₁ (translation reg) v - v = c - boundary2 y) ∧
    (∀ c : C₂ Z.TotalSpace, boundary2 c = 0 →
      ∃ v y, boundary2 v = 0 ∧ push₂ (translation reg) v - v = c - boundary3 y) ∧
    (∀ c : C₁ Z.TotalSpace, ∀ y, push₁ (translation reg) c - c = boundary2 y →
      ∃ v, boundary2 v = c) ∧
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
        IsPathConnected (H.W.proj ⁻¹' K d e a) ∧ EndLaw H.W H.l (full d e a) ∧
        (∀ y ∈ H.W.proj ⁻¹' full d e a, ∀ z ∈ Z.proj ⁻¹' full d e a,
          ∃ w, RudolphTower.forget Z H.W H.l w = z ∧ JoinedIn (H.W.proj ⁻¹' full d e a) y w) ∧
        U^M = 1 ∧ (∀ u v, (B u v).val = (2 : ZMod p)⁻¹ • avg T M s u v) ∧
        (∀ g : H.l.ker, p • g = 0) ∧ EndLaw H.W H.l (rim d) ∧
        (∀ z, Nat.card (RudolphTower.forget Z H.W H.l ⁻¹' {z}) = Nat.card E * Nat.card C) ∧
        (∀ y ∈ H.W.proj ⁻¹' rim d, ∀ z ∈ Z.proj ⁻¹' rim d,
          ∃ w, RudolphTower.forget Z H.W H.l w = z ∧ JoinedIn (H.W.proj ⁻¹' rim d) y w) ∧
        ∀ l, based deg l → ∃ e : deg (word l) = 0,
          let v := H.e ⟨H.π (word l),(H.over _).trans e⟩
          v.1 = 0 ∧ v.2.val =
            ((ab (α ∘ strip m) l).map fun z => avg T M s z.1 z.2).sum

abbrev Flat_Stmt : Prop := ∀ b : Bool, Integral (RudolphFlat.meridian b)

/-- Input is just the actual sum and an arbitrary smooth disk. The tube
and every subsequent witness are chosen in the conclusion. -/
abbrev Disks_Stmt : Prop :=
  ∀ xs k d, HasSum xs k → Disk k d →
  ∃ d' e r, Neat k d' ∧ Set.EqOn d' d circle1 ∧ Tube d' e r ∧
    ∀ a, 0 < a → a < r →
      (fun z : ↥circle1 => e (coord a false (⟨0,by simp [disk2]⟩,z))) '' Set.univ = k '' circle1 ∧
      Gluing e a false ∧ Gluing e a true ∧ Slopes e a ∧
      IsCompact (K d' e a) ∧ IsCompact (full d' e a) ∧ full d' e a ⊆ K d' e a ∧
      IsPathConnected (full d' e a) ∧ (∀ x : ↥(complement d'), AddGroup.FG (Travel x)) ∧
      ∃ x : ↥(K d' e a), x.val ∈ rim d' ∩ full d' e a ∧ x.val.val = e (1,(a : ℂ)) ∧
        ∀ s : Bool, ∃ t : Path x x,
          (∀ u, (t u).val.val = e (1,(a : ℂ) * RudolphMeridian.angle s u)) ∧
          (∀ u, (t u).val ∈ rim d' ∩ full d' e a) ∧ Integral t ∧
          Integral (t.map continuous_subtype_val) ∧
          Conclusion d' e a x.val (t.map continuous_subtype_val)

end
end Frontier.RudolphAllDisks
