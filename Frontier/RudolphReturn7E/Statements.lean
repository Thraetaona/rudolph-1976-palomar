module

public import Frontier.RudolphReturn7D.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7E
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphHandles5Cover Frontier.RudolphBookActual Frontier.RudolphBookSum
  Frontier.RudolphDiskExterior Frontier.RudolphFilled Frontier.RudolphCapPage
  Frontier.RudolphMonodromy Frontier.RudolphStride Frontier.RudolphSplit6
  Frontier.RudolphCaps5Band

def PageFix {X : Type} [TopologicalSpace X] (D : Book X) :=
  ∀ (s t : ℕ), s ≠ 0 → ∀ x, D.phase x = 1 → Fix D s x → Fix D t x →
    (∀ᶠ y in 𝓝 x, D.phase y = 1 → Fix D s y → Fix D t y) ∨
    (∀ᶠ y in 𝓝 x, D.phase y = 1 → Fix D t y → y = x)

abbrev Cap_Stmt : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {A : ∀ k, Book (Piece W k)},
    (∀ k, Ready (W k) (1/4)) → (∀ k, Separate (A k) (faceSet (W k) (1/4))) →
    ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ},
    RudolphTube.Tube d e r → 0 < a → a < r →
    ∀ {side : Bool} {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Layout W e a side P i j →
    ∀ {Q : Book ↥(outer e a)}, Fits i j A Q →
    ∀ {D : Book ↥(full d e a)}, Capping Q D →
    ∀ L : Quot (bindRim e a Q.phase) ≃ₜ ↥(page D.phase),
    (∀ (z : ↥(page Q.phase)) (t : ℝ),
      (D.flow.go (t,(L (Quot.mk _ (.inl z))).val)).val.val = (Q.flow.go (t,z.val)).val) →
    (∀ z : ↥disk2, D.flow.go (1,(L (Quot.mk _ (.inr z))).val) = (L (Quot.mk _ (.inr z))).val) →
    PageFix D

abbrev Split_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    [T2Space (Slice Z A h)] {s : ℕ} {B : Set (Slice Z A h)},
    PageFix D → (∀ y, (J y).val.val = Z.proj y.val) →
    s ≠ 0 → IsCompact B → (∀ y ∈ B, R.act s y = y) → ∀ k : ℕ, Split B (R.act k)

end Frontier.RudolphReturn7E
end
