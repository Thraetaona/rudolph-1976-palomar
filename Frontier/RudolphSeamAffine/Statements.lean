module

public import Frontier.RudolphSeamLines.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamAffine
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace
  Frontier.RudolphWedge Frontier.RudolphZHolonomy Frontier.RudolphTransport
  Frontier.RudolphSeamOrbit Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets
variable {p s r d : ℕ} [Fact p.Prime]
  {X E C : Type} [TopologicalSpace X] [AddCommGroup E] [Module (ZMod p) E]
  [AddCommGroup C] [Module (ZMod p) C] {x : X}
  {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
  {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
  (H : Refinement deg t Z (action deg T) (action deg U) α B)

def chart (z : C) : let _ := H.add; H.l.ker → E × (C ⧸ Submodule.span (ZMod p) ({z} : Set C)) :=
  let _ := H.add
  fun a => ((H.e a).1,Submodule.Quotient.mk (H.e a).2)

abbrev Chart_Stmt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {X E C : Type} [TopologicalSpace X] [AddCommGroup E]
    [Module (ZMod p) E] [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    ∀ z : C, z ≠ 0 →
    Function.Surjective (chart H z) ∧
    (∀ a b : H.l.ker, chart H z b = chart H z a ↔ ∃ n : ℕ, b.val = a.val + n • central H z) ∧
    (∀ (a : H.group) (n : ℕ), a + n • central H z = a ↔ p ∣ n)

/-- A path closing up a displaced seam supplies its right displacement v.
It suffices to verify a single s-fold closing modulo seam holonomy.
The p^r part, meridian time, and central displacement are all retained. -/
abbrev Affine_Stmt : Prop :=
  ∀ {p s r d : ℕ} [Fact p.Prime] {X E C : Type} [TopologicalSpace X] [AddCommGroup E]
    [Module (ZMod p) E] [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    let M := p^(2*r+1)
    deg t = 1 → U^M = 1 → T^(M*s) = 1 →
    ∀ z : C,
    let g := motion p r d (H.π t) (central H z)
    ∀ v : H.group, H.l (g + v) = 0 →
    (∃ j : ℕ, s • g + s • v = j • central H z) →
    let Q := C ⧸ Submodule.span (ZMod p) ({z} : Set C)
    ∃ O : Orbit (T^(M*d)).toLinearMap Q s,
      ∀ a : H.l.ker, ∃ b : H.l.ker, b.val = g + a.val + v ∧
        centers (T^(M*d)).toLinearMap O.a O.f (chart H z a) = chart H z b

end
end Frontier.RudolphSeamAffine
