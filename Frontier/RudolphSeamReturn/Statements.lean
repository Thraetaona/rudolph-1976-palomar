module

public import Frontier.RudolphSeamLift.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamReturn
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace
  Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight
  Frontier.RudolphSeamAffine Frontier.RudolphTransport Frontier.RudolphSeamLift
  Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets
variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G] {x : X}
  {Z : FiberBundleCore X X ℤ} {W : FiberBundleCore X X G} {ρ : Travel x →+ G}
  {A : Set X} {h : Z.TotalSpace → ℝ} {k : W.TotalSpace → ℝ}
  {F : Motion ↥A} {l : G →+ ℤ} {u : G}

/-- For any closing path downstairs, first apply the actual refined
page return, then lift that path. Closing just the distinguished sheet
after s steps modulo the seam yields the affine p-center orbit on all
sheets. No action on first or second coordinates is input. -/
abbrev Return_Stmt : Prop :=
  ∀ {p s r d : ℕ} [Fact p.Prime] {X E C : Type} [TopologicalSpace X] [AddCommGroup E]
    [Module (ZMod p) E] [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    let _ := H.top
    let M := p^(2*r+1)
    deg t = 1 → U^M = 1 → T^(M*s) = 1 →
    ∀ {A : Set X} {h : Z.TotalSpace → ℝ} {k : H.W.TotalSpace → ℝ} {F : Motion ↥A}
      (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
      (R : Return F H.W k H.l (H.π t) x)
      (i : C(Slice H.W A k,Slice Z A h)),
    IsCoveringMap i → (∀ b, (i b).val = forget Z H.W H.l b.val) →
    (∀ g y, i (R.act g y) = D.act (H.l g) (i y)) →
    ∀ z : C,
      let g := motion p r d (H.π t) (central H z)
      ∀ y : Slice Z A h, ∀ a : Path (D.act (H.l g) y) y,
      let S := ↥(i ⁻¹' {y})
      ∀ b : S,
      ∃ (e : H.l.ker ≃ S) (step : S → S), e 0 = b ∧
        (∀ w, (e w).val.val = deck H.W w.val b.val.val) ∧
        (∀ c : S, ∃ q : Path (R.act g c.val) (step c).val, ∀ t, i (q t) = a t) ∧
        ((∃ j : ℕ, (step^[s] b).val.val = deck H.W (j • central H z) b.val.val) →
          let Q := C ⧸ Submodule.span (ZMod p) ({z} : Set C)
          ∃ O : Orbit (T^(M*d)).toLinearMap Q s,
            ∀ c : S, centers (T^(M*d)).toLinearMap O.a O.f (chart H z (e.symm c)) =
              chart H z (e.symm (step c)))

end
end Frontier.RudolphSeamReturn
