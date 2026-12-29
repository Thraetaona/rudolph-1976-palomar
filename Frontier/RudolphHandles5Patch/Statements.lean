module

public import Frontier.RudolphHandles5Order.Proofs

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

namespace Frontier.RudolphHandles5Patch

open Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Detect
  Frontier.RudolphHandles5Tree Frontier.RudolphHandles5Order
  Frontier.RudolphHandleCups Frontier.RudolphZHolonomy Frontier.RudolphTested
  Frontier.RudolphSeamOrbit Frontier.RudolphBookCyclic Frontier.RudolphBookAnnuli
  Frontier.RudolphBookLoops Frontier.RudolphLocal5 Frontier.RudolphLagFinish

variable {N S : ℕ} {D : Forest N} {Y : Type} [TopologicalSpace Y]
  {X : Type} [TopologicalSpace X] {A : Set X}
  {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
  {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

def permute (P : Handles D Y) (e : Equiv.Perm (Fin P.g)) : Handles D Y :=
  ⟨P.home,P.g,P.a ∘ e,P.b ∘ e,P.node ∘ e⟩

/-- Only the handle loops on each single piece, the local boundary
equations with immediate children, and the root cap are requested. -/
def Patches (V : ∀ i, Cut D i R) (P : Handles D (Slice Z A h)) :=
  ∃ (u : Fin N → Radial) (a : ∀ i c, Path P.home (seam (V i) (u i) c 1)) (p : Blocks D P.g),
    Own D P.node p ∧ Budget D p ∧
    let t := fun i c => -cls (based (V i) (u i) c (a i c))
    Equations D (fun v => cls (P.edge v)) t p ∧ Cap D t

abbrev Permute_Stmt : Prop :=
  ∀ {N : ℕ} {D : Forest N} {Y : Type} [TopologicalSpace Y]
    {k : Type} [Field k] {P : Handles D Y} {L : Fin N → Set Y},
    Attached P L → Sees P k → ∀ e : Equiv.Perm (Fin P.g),
    Attached (permute P e) L ∧ Sees (permute P e) k

abbrev Patch_Stmt : Prop :=
  ∀ {N S : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] {A : Set X}
    {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {V : ∀ i, Cut D i R} {P : Handles D (Slice Z A h)},
    Numeric D S → S ≠ 0 → Patches V P →
    ∃ e : Equiv.Perm (Fin P.g), (permute P e).relation ∧
      2 * (permute P e).g ≤ Fintype.card (Crop D) ∧ Nonempty (Words V (permute P e))

abbrev Assemble_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X}
    {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    [T2Space (Slice Z A h)] [CompactSpace (Slice Z A h)] [PathConnectedSpace (Slice Z A h)]
    {n m p : ℕ} [Fact p.Prime] {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {v : Fin n → ℤ} {ζ : GaloisField p 2} {rev : Equiv.Perm (Ix G.D)}
    {U : Family G.D (forward R)} {L : Fin G.N → Set (Slice Z A h)}
    {V : ∀ i, Cut G.D i R} {P : Handles G.D (Slice Z A h)},
    Thick (Slice Z A h × Circle) → Selected G v p ζ rev → Sections U L →
    (∀ i, ∃ w, boundary2 w = RudolphHandle4Cycles.strip (U i)) →
    Patches V P → Attached P L → Sees P (GaloisField p 2) →
    ∃ Q : Handles G.D (Slice Z A h), Q.relation ∧ Nonempty (Words V Q) ∧
      ∃ T : Tests Q (forward R) (GaloisField p 2),
        ∀ z : closed (GaloisField p 2) (Slice Z A h), ∀ i j, samples T z i j = readCell (U i) z j

end Frontier.RudolphHandles5Patch
end
