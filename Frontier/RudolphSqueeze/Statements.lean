module

public import Frontier.RudolphCapCycle.Proofs
public import Frontier.RudolphCapPage.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSqueeze
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphSmall Frontier.RudolphMayer Frontier.RudolphOriented Frontier.RudolphCapCycle Frontier.RudolphSmooth Frontier.RudolphCapPage Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {d : Loop} {e : OpenPartialHomeomorph E E} {a r : ℝ}
    {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)} {s : Bool}

/-- The actual quotient needs no assumed orientation action, even in
integral homology. Only the uncapped page has to have zero second homology. -/
abbrev Closed_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d : Loop} {e : OpenPartialHomeomorph E E} {a r : ℝ}
    {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)} {s : Bool},
    Tube d e r → 0 < a → a < r → Matches s φ F →
    ∀ (L : Quot (bindRim e a φ) ≃ₜ X) (v : X ≃ₜ X) (j : C(X,E)),
      (∀ y, j (L (Quot.mk _ (.inl y))) = y.val.val) →
      (∀ z, v (L (Quot.mk _ (.inr z))) = L (Quot.mk _ (.inr z))) →
    Vanish ↥(page φ) → ∀ c : C₂ X, boundary2 c = 0 → RudolphOriented.preserves v c

abbrev Slice_Stmt : Prop :=
  ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {a r : ℝ}
    {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)} {s : Bool},
    Tube d e r → 0 < a → a < r → Matches s φ F →
    ∀ {Φ : C(↥(full d e a),Circle)} {M : Motion ↥(full d e a)}
      (P : Quot (bindRim e a φ) ≃ₜ ↥(page Φ)),
      (∀ (y : ↥(page φ)) (t : ℝ),
        (M.go (t,(P (Quot.mk _ (.inl y))).val)).val.val = (F.go (t,y.val)).val) →
      (∀ z : ↥disk2, M.go (1,(P (Quot.mk _ (.inr z))).val) = (P (Quot.mk _ (.inr z))).val) →
    ∀ {x : ↥(complement d)} {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ}
      {h : Z.TotalSpace → ℝ} (D : Return M Z h (AddMonoidHom.id ℤ) 1 x)
      (i : Slice Z (full d e a) h ≃ₜ ↥(page Φ)), (∀ y, (i y).val.val = Z.proj y.val) →
    Vanish ↥(page φ) → ∀ c : C₂ (Slice Z (full d e a) h), boundary2 c = 0 →
      RudolphOriented.preserves (D.act 1) c

end
end Frontier.RudolphSqueeze
