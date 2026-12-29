module

public import Frontier.RudolphRadial.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRimAction
open Frontier.RudolphZSurface
open Frontier.RudolphHelix Frontier.RudolphHandleCharacters Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval
noncomputable section


/-- A coordinate on each component, with the actual circle map and
positive lift of the seam parameter for every fixed component. -/
def Realizes {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} (i : C(Y,X)) (a : C(Circle,X)) (v : Y ≃ₜ Y)
    (O : Orbit T Q s) (θ : CentersOf O → ℝ) : Prop :=
  ∃ (step : Fiber i a → Fiber i a) (L : Circles i a p step) (u : Fiber i a → E × Q),
    Function.Surjective u ∧
    (∀ b c, u b = u c ↔ JoinedIn (i ⁻¹' Set.range a) b.val c.val) ∧
    (∀ b c, centers T O.a O.f (u b) = u c ↔ JoinedIn (i ⁻¹' Set.range a) (v b.val) c.val) ∧
    (∀ y ∈ i ⁻¹' Set.range a, v y ≠ y) ∧
    ∀ f : CentersOf O, ∃ b, u b = f.val ∧ ∀ t, v (L.walk b t) = L.walk b (t+p*(θ f))

abbrev Ring_Stmt : Prop :=
  ∀ {p s r : ℕ} [Fact p.Prime] {X E C : Type} [TopologicalSpace X] [T2Space X] [AddCommGroup E]
    [Module (ZMod p) E] [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    let _ := H.top
    let M := p^(2*r+1)
    let N := p^(2*(r+1)+1)
    deg t = 1 → U^M = 1 → T^(M*s) = 1 → (∀ g : H.l.ker, p • g = 0) →
    3 < p → (s : ZMod p) ≠ 0 →
    ∀ (reg : Regular deg Z) {A : Set X} {h : Z.TotalSpace → ℝ} {k : H.W.TotalSpace → ℝ} {F : Book ↥A}
      (D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x)
      (R : Return F.flow H.W k H.l (H.π t) x) (i : C(Slice H.W A k,Slice Z A h)),
    Principal i (action0 R) → (∀ b, (i b).val = forget Z H.W H.l b.val) →
    (∀ g y, i (R.act g y) = D.act (H.l g) (i y)) →
    ∀ {n : ℕ} {L : Forest n} {j : Fin n} {S : ℕ}, Numeric L S → S ∣ s →
    ∀ (V : Cut (D := F) L j D) {y : Slice Z A h}
      (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) y.val)
      (u : Radial) (c : Fin (L.copies j)) (a : Path y (seam V u c 1)) (z w : C), z ≠ 0 →
      H.π (project reg base (RudolphBookLoops.based V u c a)) = central H w →
      (∀ g, AddCommute g (central H w)) → (w = z ∨ w = -z) →
      ∀ m : ℕ, ((p-1)/2) • z = m • w →
      ∀ side : Bool,
      let f := seam V (rim side) c
      let d := L.copies j
      let G := motion p (r+1) d (H.π t) (central H z)
      let Q := C ⧸ Submodule.span (ZMod p) ({z} : Set C)
      ∃ (O : Orbit (T^(N*d)).toLinearMap Q s) (θ : CentersOf O → ℝ),
        Realizes i f (R.act G) O θ ∧
        ∀ a, Lift p s (r+1) ((m:ℝ)/p) (turns (speed L j side)) (θ a)

end
end Frontier.RudolphRimAction
