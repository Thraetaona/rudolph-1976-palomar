module

public import Frontier.RudolphMonodromy.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPageTower
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphHeightBoundary
  Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphMonodromy
  Frontier.RudolphTower Frontier.RudolphTransport
noncomputable section

variable {X E C : Type} [TopologicalSpace X] [AddCommGroup E] [AddCommGroup C]
  {x : X} {A : Set X} {φ : C(↥A,Circle)} {F : Motion ↥A}
  {deg : Travel x →+ ℤ} {t : Path x x} {Z : FiberBundleCore X X ℤ}
  {h : Z.TotalSpace → ℝ} {p : ℕ} [Module (ZMod p) E] [Module (ZMod p) C]
  {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {a : Travel x → E}
  {B : E →+ E →+ C}

/-- The exact lift of the return for the given refinement, with no basepoint
adjustment and no independent choice on a component. The map on the page
is the restriction of the supplied covering map on total spaces. -/
def Compatible (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    (H : Refinement deg (cls t) Z (action deg T) (action deg U) a B) : Prop :=
  let _ := H.add
  let _ := H.top
  let f := RudolphTower.forget Z H.W H.l
  let k := h ∘ f
  let u := H.π (cls t)
  ∃ (R : Return F H.W k H.l u x)
    (i : C(Slice H.W A k,Slice Z A h)),
    IsCoveringMap i ∧ (∀ z, (i z).val = f z.val) ∧
    (∀ y, Nonempty ((i ⁻¹' {y}) ≃ (E × C))) ∧
    Carries R.lines D.lines f 0 i ∧
    (∀ g y, i (R.act g y) = D.act (H.l g) (i y)) ∧
    (∀ y, i (R.act u y) = D.act 1 (i y)) ∧
    ∀ (n : ℕ) (g : H.l.ker) (y : Slice H.W A k), y.val = ⟨x,g.val⟩ →
      ((R.act u)^[n] y).val =
        ⟨x,(H.e.symm ((T^n) (H.e g).1,(U^n) (H.e g).2)).val⟩

abbrev Compatible_Stmt : Prop :=
  ∀ {X E C : Type} [TopologicalSpace X] [AddCommGroup E] [AddCommGroup C]
    {x : X} {A : Set X} {φ : C(↥A,Circle)} {F : Motion ↥A}
    {deg : Travel x →+ ℤ} {t : Path x x} {Z : FiberBundleCore X X ℤ}
    {h : Z.TotalSpace → ℝ} {p : ℕ} [Module (ZMod p) E] [Module (ZMod p) C]
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {a : Travel x → E}
    {B : E →+ E →+ C}, IsCompact A → Based t φ F → Regular deg Z → deg (cls t) = 1 →
    Reads x φ Z h → ∀ (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    (H : Refinement deg (cls t) Z (action deg T) (action deg U) a B),
      let _ := H.add
      let _ := H.top
      Both H.W H.l (h ∘ RudolphTower.forget Z H.W H.l) → Compatible D H

end
end Frontier.RudolphPageTower
