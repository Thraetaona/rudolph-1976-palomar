module

public import Frontier.RudolphSurface7IWall.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface7JPropagate
open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Rim
  Frontier.RudolphHandle4Radial Frontier.RudolphCircle
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe
  Frontier.RudolphHandles5Layer Frontier.RudolphHandles5Rank Frontier.RudolphSurface7AGrid
  Frontier.RudolphSurface7BTree Frontier.RudolphSurface7CTour Frontier.RudolphSurface7DCollect
  Frontier.RudolphSurface7EInk
open Frontier.RudolphSurface7FProbe Frontier.RudolphSurface6CPaths 
  Frontier.RudolphPageH1 Frontier.RudolphHandles5Turn FreeAddCommGroup
open Frontier.RudolphSurface7GSignal Frontier.RudolphSurface6DTable Frontier.RudolphSurface6AWord
  Frontier.RudolphSurface6EScan Frontier.RudolphZRoots
open Frontier.RudolphSurface7HPanel Frontier.RudolphHandles5Order
  Frontier.RudolphSeamPaths Frontier.RudolphSurface6GFrame Frontier.RudolphHandlePeriods
  Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Detect Frontier.RudolphHandles5Patch
open Frontier.RudolphSurface7IWall
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


abbrev Propagate_Stmt : Prop :=
  ∀ {N S : ℕ} {B : Forest N}, Numeric B S →
    ∀ {T : Fin N → Type} (w : ∀ i, T i) (law : ∀ i j, T i → T j → Prop),
    (∀ i j, Child B i j → ∀ x, ∃ y, law i j x y) →
    ∃ g : ∀ i, T i, (∀ i, B.root i = i → g i = w i) ∧
      ∀ i j, Child B i j → law i j (g i) (g j)

def raster (p : ℕ) (L : List ℕ) (pe : L.Perm (List.range p)) :=
  L.attach.map (fun b => (⟨b.val,List.mem_range.mp (pe.mem_iff.mp b.property)⟩ : Fin p))

abbrev Raster_Stmt : Prop :=
  ∀ {n p m : ℕ} (L : List ℕ) (pe : L.Perm (List.range p)) (e : Fin n × Fin p ≃ Fin m),
    (∀ d, (∑ c, ((raster p L pe).map fun b => e (c,b)).count d) = 1) ∧
    ∀ {α : Type} (F : Fin m → α) (c : Fin n) (f : ℕ → α),
      (∀ b : Fin p, F (e (c,b)) = f b.val) →
      (((raster p L pe).map fun b => e (c,b)).map F) = L.map f

end Frontier.RudolphSurface7JPropagate
end

