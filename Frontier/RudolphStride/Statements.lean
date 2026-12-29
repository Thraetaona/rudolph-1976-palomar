module

public import Frontier.RudolphOutcome.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphStride
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G] {x : X}
  {W : FiberBundleCore X X G} {A : Set X} {k : W.TotalSpace → ℝ}
  {F : Motion ↥A} {l : G →+ ℤ} {u : G}

/-- A return on a torsor can have a translational error after s steps.
One factor p suffices to kill it. No distinguished fixed sheet is assumed. -/
abbrev Drift_Stmt : Prop :=
  ∀ {p s : ℕ} {X G Y : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {W : FiberBundleCore X X G} {A : Set X} {k : W.TotalSpace → ℝ}
    {F : Motion ↥A} {l : G →+ ℤ} {u : G} (R : Return F W k l u x)
    (a : Y → Slice W A k), Function.Injective a →
    (∀ b c, ∃ w : l.ker, a c = R.act w.val (a b)) →
    (∀ g : l.ker, p • g = 0) → ∀ (g : G), (∀ w : l.ker, AddCommute (s • g) w.val) →
    ∀ step : Y → Y,
    (∀ w : l.ker, ∀ b c, a c = R.act w.val (a b) →
      a (step c) = R.act (g + w.val - g) (a (step b))) →
    ∀ b, step^[s*p^2] b = b

/-- Keep the cover and character data. Use the next odd power of the
same prime solely in the test motion. All lifts of each periodic point
are fixed by the unshifted s-return, and none by the shifted one. -/
abbrev Stride_Stmt : Prop :=
  ∀ {p s r d : ℕ} [Fact p.Prime] {X E C : Type} [TopologicalSpace X] [AddCommGroup E]
    [Module (ZMod p) E] [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    let _ := H.top
    let M := p^(2*r+1)
    let N := p^(2*(r+1)+1)
    deg t = 1 → U^M = 1 → T^(M*s) = 1 → (∀ g : H.l.ker, p • g = 0) →
    ∀ {A : Set X} {h : Z.TotalSpace → ℝ} {k : H.W.TotalSpace → ℝ} {F : Motion ↥A}
      (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
      (R : Return F H.W k H.l (H.π t) x)
      (i : C(Slice H.W A k,Slice Z A h)),
    Principal i (action0 R) →
    (∀ g y, i (R.act g y) = D.act (H.l g) (i y)) →
    ∀ z : C, z ≠ 0 → 3 < p → (s : ZMod p) ≠ 0 →
    let w := ((p-1)/2) • central H z
    let g := motion p (r+1) d (H.π t) (central H z)
    ∀ b, D.act (s • H.l ((M*d) • H.π t)) (i b) = i b →
      (R.act ((N*d) • H.π t))^[s] b = b ∧
      ((R.act g)^[s] b).val = deck H.W (s • w) b.val ∧
      (R.act g)^[s] b ≠ b ∧ R.act g b ≠ b

end
end Frontier.RudolphStride
