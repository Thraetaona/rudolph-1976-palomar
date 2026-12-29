module

public import Frontier.RudolphCaps5Mount.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Actual
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section


open Frontier.RudolphHelix Frontier.RudolphHandleCharacters Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval



open Frontier.RudolphRimAction Frontier.RudolphSeamLines Frontier.RudolphSeamCriteria

open Frontier.RudolphPlaces

open Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Mount Frontier.RudolphEnds4

variable {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {L : Forest n} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

def Region (V : ∀ j, Cut (D := F) L j D) (s : ℕ) (B : Set (Slice Z A h)) : Prop :=
  (∀ j c d, ring (V j) c d ⊆ B) ∧ MapsTo (D.act 1) B B ∧ ∀ y ∈ B, D.act s y = y

def trim (V : ∀ j, Cut (D := F) L j D) : Set (Slice Z A h) :=
  {y | ¬ ∃ j c z r, r ≠ RudolphBookCyclic.inner ∧ r ≠ outerRim ∧ (V j).circles (c,z,r) = y}

abbrev Region_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {L : Forest n} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {s S : ℕ}, Numeric L S → S ∣ s →
    ∀ (V : ∀ j, Cut (D := F) L j D),
      Region V s {y | D.act s y = y} ∧
      ((∀ j c d, ring (V j) c d ⊆ trim V) → (∀ y ∈ trim V, D.act s y = y) →
        Region V s (trim V))

/- Test on the original refinement, using the given P on all its sheets.
The periodic region can be chosen independently of the least node. -/
set_option maxHeartbeats 2400000 in
abbrev Actual_Stmt : Prop :=
  ∀ {p s r : ℕ} [Fact p.Prime] {X E C : Type} [TopologicalSpace X] [T2Space X] [AddCommGroup E]
    [Module (ZMod p) E] [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    let _ := H.top
    let M := p^(2*r+1)
    let N := p^(2*(r+1)+1)
    Finite H.l.ker → deg t = 1 → U^M = 1 → T^(M*s) = 1 → (∀ g : H.l.ker, p • g = 0) →
    3 < p → (s : ZMod p) ≠ 0 →
    ∀ (reg : Regular deg Z) {A : Set X} {h : Z.TotalSpace → ℝ} {F : Book ↥A}
      (D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x)
      (R : Return F.flow H.W (h ∘ forget Z H.W H.l) H.l (H.π t) x) (i : C(Slice H.W A (h ∘ forget Z H.W H.l),Slice Z A h)),
    (∀ b, (i b).val = forget Z H.W H.l b.val) →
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
      ∀ P : Points B f l p s (r+1) (T^(N*L.copies l)).toLinearMap Q,
        let rims : Rims B (Slice Z A h) := fun j c side => seam (V j) (rim side) c
        Agrees (L := B) i rims (R.act g) P →
        ∀ U, Region V s U →
          (∀ b ∈ i ⁻¹' U, (R.act g)^[s] b ≠ b ∧ (R.act g)^[s*p] b = b) ∧
          Nonempty (Capped (L := B) i rims (R.act g) (i ⁻¹' U) P)

end
end Frontier.RudolphCaps5Actual
