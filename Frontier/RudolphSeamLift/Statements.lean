module

public import Frontier.RudolphSeamAffine.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamLift
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace
  Frontier.RudolphHandleCharacters Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit
  Frontier.RudolphSeamAffine Frontier.RudolphTransport
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddGroup G] [TopologicalSpace G] {x : X} {Z : FiberBundleCore X X ℤ}
  {deg : Travel x →+ ℤ} {W : FiberBundleCore X X G} {ρ : Travel x →+ G}

/-- A central based projection determines free monodromy at every sheet,
regardless of which components meet the chosen page. -/
abbrev Endpoint_Stmt : Prop :=
  ∀ {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [TopologicalSpace G]
    {x : X} {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {W : FiberBundleCore X X G}
    {ρ : Travel x →+ G} (reg : Regular deg Z) (_cov : Regular ρ W)
    {A : Set X} {h : Z.TotalSpace → ℝ} (i : C(Y,Slice Z A h)) (ι : C(Y,W.TotalSpace)),
    IsCoveringMap i → (∀ b, W.proj (ι b) = Z.proj (i b).val) →
    ∀ {y : Slice Z A h} (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) y.val)
      (p : Path y y) (w : G), ρ (project reg base p) = w → (∀ a, AddCommute a w) →
    ∀ b, i b = y → ∃ d, i d = y ∧ ι d = deck W w (ι b) ∧ ∃ q : Path b d, ∀ t, i (q t) = p t

/-- Exact period of the lifted page seam, for all starting sheets.
The covering map in the premise is the one produced by Assembled. -/
abbrev Order_Stmt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {X E C : Type} [TopologicalSpace X] [AddCommGroup E]
    [Module (ZMod p) E] [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    let _ := H.top
    ∀ (reg : Regular deg Z) {A : Set X} {h : Z.TotalSpace → ℝ} {k : H.W.TotalSpace → ℝ}
      (i : C(Slice H.W A k,Slice Z A h)),
    IsCoveringMap i → (∀ b, (i b).val = forget Z H.W H.l b.val) →
    ∀ {y : Slice Z A h} (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) y.val)
      (l : Path y y) (z : C), z ≠ 0 →
    H.π (project reg base l) = central H z → (∀ a, AddCommute a (central H z)) →
    let F := ↥(i ⁻¹' {y})
    ∃ step : F → F,
      (∀ b : F, ∃ q : Path b.val (step b).val, ∀ t, i (q t) = l t) ∧
      (∀ b : F, ∀ n : ℕ, (step^[n] b).val.val = deck H.W (n • central H z) b.val.val) ∧
      ∀ b : F, ∀ n : ℕ, step^[n] b = b ↔ p ∣ n

end
end Frontier.RudolphSeamLift
