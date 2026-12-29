module

public import Frontier.RudolphSurface6LGraph.Proofs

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
namespace Frontier.RudolphSurface6MWeight

open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select
open Frontier.RudolphSurface6KPath Frontier.RudolphSurface6JActual
  Frontier.RudolphSurface6DTable Frontier.RudolphSurface6GFrame
  Frontier.RudolphSurface6FMark Frontier.RudolphHandles5Order Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Tests
open Frontier.RudolphSurface6LGraph Frontier.RudolphSurface6EScan Frontier.RudolphSurface6CPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphPageH1 Frontier.RudolphHandlePeriods
  Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Detect Frontier.RudolphHandles5Patch
  Frontier.RudolphLagFinish Frontier.RudolphXPage Frontier.RudolphHandles5Region
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}



variable {Y : Type} [TopologicalSpace Y] {y : Y} {T : C(Y,Y)}

/-- Integral change of coordinates between subdivision edges and the
p-step arcs sampled by the bridge probes. -/
def Coordinates (U : Family B T) (S : Fin N → Set Y) (r : Crop B → ℤ) (g : Travel y) (n : ℤ) :=
  ∃ w : Crop B → ℤ, (∀ e, Mark U S e g (w e)) ∧ (∑ e, r e * w e) = n

def Crossed (U : Family B T) (S : Fin N → Set Y) (L : Roads B y) :=
  ∃ (r s : Crop B → ℤ) (m : Travel y → Ink), Cross B L m ∧
    ∀ i c, ∀ d ∈ L i c, Coordinates U S r d.1 (m d.1).1 ∧
      Coordinates U S s d.1 (m d.1).2 ∧ ((m d.1).1 = 0 ∨ (m d.1).2 = 0)

abbrev Combine_Stmt : Prop :=
  ∀ {N W : ℕ} {B : Forest N} {Y k : Type} [TopologicalSpace Y] [Field k]
    {T : C(Y,Y)} {U : Family B T} {S : Fin N → Set Y},
    RudolphZRoots.Numeric B W → (W:k) ≠ 0 → Supported U S →
    ∀ (y : Y) (r : Crop B → ℤ), ∃ (z : closed k Y) (u : Travel y →+ k),
      RudolphSurface6CPaths.Reads z u ∧ ∀ g n, Coordinates U S r g n → u g = n

abbrev Initial_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X}
    {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x} [T2Space (Slice Z A h)]
    {n m p : ℕ} [Fact p.Prime] {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {v : Fin n → ℤ} {ζ : GaloisField p 2} {rev : Equiv.Perm (Ix G.D)}
    {U : Family G.D (forward R)} {sites : Fin G.N → Set (Slice Z A h)}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}
    {y : Slice Z A h} {a : ∀ z, Path y z} {f} {g : ∀ i, Fin (G.D.copies i) → Travel y}
    {L : Roads G.D y},
    Selected G v p ζ rev → Sections U sites → ReadsGraph J V a f →
    Good G.D sites L → Crossed U sites L → Edges G.D L (outline G.D a f g) →
    Cap G.D (outline G.D a f g) →
      ∃ P : Handles G.D (Slice Z A h), Patches V P ∧ Attached P sites ∧ Sees P (GaloisField p 2)

end Frontier.RudolphSurface6MWeight
end

