module

public import Frontier.RudolphSurface6FMark.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6GFrame

open Frontier.RudolphSurface6AWord Frontier.RudolphSurface6CPaths
  Frontier.RudolphSurface6DTable Frontier.RudolphSurface6FMark
  Frontier.RudolphHandlePeriods Frontier.RudolphTowers Frontier.RudolphBookGlue
  Frontier.RudolphHandle4Tests Frontier.RudolphPhase Frontier.RudolphMonodromy
  Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookAnnuli
  Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Tree Frontier.RudolphHandles5Order
  Frontier.RudolphHandles5Detect Frontier.RudolphHandles5Patch Frontier.RudolphSeamOrbit
  Frontier.RudolphZRoots Frontier.RudolphXPage Frontier.RudolphSmoothSigned
  Frontier.RudolphSmooth Frontier.RudolphLagFinish Frontier.RudolphSeamPaths
variable {N : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] {A : Set X}
  {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
  {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

/-- First read the exterior of the piece, then subtract its ordered holes.
Only the edges of the embedded graph are needed. -/
def Edges {Y : Type} [TopologicalSpace Y] {y : Y} (D : Forest N)
    (L : Roads D y) (t : ∀ i, Fin (D.copies i) → Travel y) :=
  ∀ i,
    ((∀ j, D.Below i j → j = i) ∧ ∀ c, walk id (L i c) = t i c) ∨
    ∃ j, D.root j = D.root i ∧ D.copies i < D.copies j ∧
      (∀ k, D.Below k j → k ≠ j → D.Below k i) ∧
      ∃ holes : Fin (D.copies i) → List (Fin (D.copies j)),
        (∀ d, (∑ c, (holes c).count d) = 1) ∧
        ∀ c, walk id (L i c) = t i c - ((holes c).map (t j)).sum

def Drawing (V : ∀ i, Cut D i R) (sites : Fin N → Set (Slice Z A h)) (U : Family D (forward R)) :=
  ∃ (y : Slice Z A h) (u : Fin N → Radial) (a : ∀ i c, Path y (seam (V i) (u i) c 1))
    (L : Roads D y),
    Good D sites L ∧ Interlace U sites L ∧
    let t := fun i c => -cls (RudolphBookLoops.based (V i) (u i) c (a i c))
    Edges D L t ∧ Cap D t

abbrev Initial_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X}
    {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x} [T2Space (Slice Z A h)]
    {n m p : ℕ} [Fact p.Prime] {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {v : Fin n → ℤ} {ζ : GaloisField p 2} {rev : Equiv.Perm (Ix G.D)}
    {U : Family G.D (forward R)} {sites : Fin G.N → Set (Slice Z A h)}
    {V : ∀ i, Cut G.D i R},
    Selected G v p ζ rev → Sections U sites → Drawing V sites U →
      ∃ P : Handles G.D (Slice Z A h), Patches V P ∧ Attached P sites ∧ Sees P (GaloisField p 2)

abbrev Continue_Stmt : Prop :=
  ∀ {X k : Type} [TopologicalSpace X] [Field k] {A : Set X}
    {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    [T2Space (Slice Z A h)] {N S : ℕ} {D : Forest N}
    {U : Family D (forward R)} {sites : Fin N → Set (Slice Z A h)} {V : ∀ i, Cut D i R},
    Numeric D S → (S:k) ≠ 0 → Sections U sites → Drawing V sites U →
      ∃ P : Handles D (Slice Z A h), Patches V P ∧ Attached P sites ∧ Sees P k

end Frontier.RudolphSurface6GFrame
end

