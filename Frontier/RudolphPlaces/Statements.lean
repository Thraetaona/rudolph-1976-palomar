module

public import Frontier.RudolphRimAction.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPlaces
open Frontier.RudolphZSurface
open Frontier.RudolphHelix Frontier.RudolphHandleCharacters Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval
noncomputable section


open Frontier.RudolphRimAction Frontier.RudolphSeamLines Frontier.RudolphSeamCriteria

def Agrees {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    (i : C(Y,X)) (a : ∀ j, Fin (L.copies j) → Bool → C(Circle,X)) (v : Y ≃ₜ Y)
    (P : Points L f l p s r T Q) : Prop :=
  ∀ j ∈ returning L f l, ∀ c side,
    Realizes i (a j c side) v (P.actions j c side)
      (fun x => if side then P.angle j c side x else -P.angle j c side x)

abbrev Flip_Stmt : Prop :=
  ∀ {p s r : ℕ} {u a θ : ℝ}, Lift p s r u a θ → Lift p s r (-u) (-a) (-θ)

abbrev All_Stmt : Prop :=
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
    ∀ {n : ℕ} {L : Forest n} {S : ℕ}, Numeric L S → S ∣ s → (∀ j, (L.copies j).Coprime p) →
    ∀ (V : ∀ j, Cut (D := F) L j D) {y : Slice Z A h}
      (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) y.val)
      (u : Fin n → Radial) (a : ∀ j c, Path y (seam (V j) (u j) c 1)) (z : Fin n → C),
      (∀ j, (∀ g, AddCommute g (central H (z j))) ∧
        ∀ c, H.π (project reg base (RudolphBookLoops.based (V j) (u j) c (a j c))) = central H (z j)) →
      ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] (block : Fin n → ℕ)
        (f : (Fin n → K) →ₗ[K] M),
      let B := { L with block := block }
      Classified p B f z → ∀ l, least B f l →
      let g := motion p (r+1) (L.copies l) (H.π t) (central H (z l))
      let Q := C ⧸ Submodule.span (ZMod p) ({z l} : Set C)
      ∃ P : Points B f l p s (r+1) (T^(N*L.copies l)).toLinearMap Q,
        Agrees (L := B) i (fun j c side => seam (V j) (rim side) c) (R.act g) P

end
end Frontier.RudolphPlaces
