module

public import Frontier.RudolphHandles5Layer.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Place

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled
open Frontier.RudolphHandles5Cover Frontier.RudolphTrace
open Frontier.RudolphHandles5Layer

variable {n p q : ℕ} {Y : Type} [TopologicalSpace Y] {f : C(Y,Y)}

def Local (B : Bridge f n p q) (s : Set Y) : Prop :=
  ∃ (z : Circle) (ι : Fin n → C(layer p q,Y)), (z:ℂ)^q = -1 ∧
    (∀ a, Function.Injective (ι a)) ∧
    (∀ a x, ¬RudolphHandles5Probe.rim p q x → ι a x ∈ interior (range (ι a))) ∧
    (∀ a (b : Fin p) (c : Fin (q-1)) (t : I), ∃ x : layer p q,
      x.val.val = track p q z b.val c.val t ∧ ι a x = arcAt B a b c t) ∧
    (∀ a x, ι a x ∈ s) ∧ ∀ a d x y, ι a x = ι d y → a = d

abbrev Local_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n p q : ℕ}, 0 < n → 2 ≤ p → 0 < q →
    ∀ {b : ℝ} {C : Book ↥(shell p q)} {e}, Pattern p q b C → Site C D n e → Clear e ∅ →
    ∀ (J : Slice Z A h ≃ₜ ↥(page D.phase)), (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x,
    ∃ (B : Bridge (forward R) n p q) (r : C(Circle,Slice Z A h)),
      Located (D := D) B ∧ Companion (D := D) B r ∧
      Function.Injective r ∧ Null r ∧ (∃ w, boundary2 w = strip B) ∧
      Local B {y | (J y).val ∈ range e}

abbrev Place_Stmt : Prop :=
  ∀ {u m : ℕ} {K : Fin u → Loop} {idx : Fin m → Fin u} {pos : Fin m → Bool}
    (G : Diagram K idx pos) {X : Type} [TopologicalSpace X] [T2Space X]
    {A : Set X} {D : Book ↥A}, Framed G D →
    ∀ {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
      (J : Slice Z A h ≃ₜ ↥(page D.phase)), (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x,
      ∃ (B : Family G.D (forward R)) (r : Fin G.N → C(Circle,Slice Z A h)),
      (∀ i, Located (D := D) (B i) ∧ Companion (D := D) (B i) (r i) ∧
        Function.Injective (r i) ∧ Null (r i) ∧ (∃ w, boundary2 w = strip (B i))) ∧
      Placed B ∧ Independent B

end Frontier.RudolphHandles5Place
end
