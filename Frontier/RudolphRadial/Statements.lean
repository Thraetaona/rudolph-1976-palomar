module

public import Frontier.RudolphHelix.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRadial
open Frontier.RudolphHelix Frontier.RudolphHandleCharacters Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {L : Forest n} {j : Fin n} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}


abbrev Transport_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {L : Forest n} {j : Fin n} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {deg : Travel x →+ ℤ} (reg : Regular deg Z) (V : Cut (D := F) L j D)
    {y : Slice Z A h} (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) y.val)
    (r r' : Radial) (c : Fin (L.copies j)) (a : Path y (seam V r c 1)),
    ∃ u : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) (seam V r' c 1).val,
      project reg u (loop (seam V r' c)) = project reg base (RudolphBookLoops.based V r c a)

abbrev Circles_Stmt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {X E C : Type} [TopologicalSpace X] [T2Space X] [AddCommGroup E]
    [Module (ZMod p) E] [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    let _ := H.top
    ∀ (reg : Regular deg Z) {A : Set X} {h : Z.TotalSpace → ℝ} {k : H.W.TotalSpace → ℝ}
      (i : C(Slice H.W A k,Slice Z A h)), IsCoveringMap i →
    (∀ b, (i b).val = forget Z H.W H.l b.val) →
    ∀ {F : Book ↥A} {n : ℕ} {L : Forest n} {j : Fin n}
      {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
      (V : Cut (D := F) L j D) {y : Slice Z A h}
      (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) y.val)
      (r : Radial) (c : Fin (L.copies j)) (a : Path y (seam V r c 1)) (z : C), z ≠ 0 →
      H.π (project reg base (RudolphBookLoops.based V r c a)) = central H z →
      (∀ g, AddCommute g (central H z)) →
      ∀ r' : Radial, let f := seam V r' c
        Topology.IsEmbedding f ∧ ∃ step : Fiber i f → Fiber i f,
          Nonempty (Circles i f p step) ∧
          ∀ b : Fiber i f, ∀ n : ℕ, (step^[n] b).val.val = deck H.W (n • central H z) b.val.val

end
end Frontier.RudolphRadial
