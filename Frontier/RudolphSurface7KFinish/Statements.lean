module

public import Frontier.RudolphSurface7JPropagate.Proofs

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
namespace Frontier.RudolphSurface7KFinish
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
open Frontier.RudolphSurface7JPropagate
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


variable {y : Y}

def lineAt (B : Forest N) (a : ∀ z : Y, Path y z) (E : Matrices B Y) (i : Fin N)
    (g : Fin (B.copies i) → Travel y) (c : Fin (B.copies i)) :=
  walk id (script (B.p i) (B.q i) (labels a (E i c)) (g c) (B.positive (B.root i)))

def total {Q : Type} [AddGroup Q] (g w : Q) := g + w - g

def ringAt (B : Forest N) (a : ∀ z : Y, Path y z)
    (f : ∀ i, Fin (B.copies i) → C(ℝ,Y)) (i : Fin N)
    (g : Fin (B.copies i) → Travel y) (c : Fin (B.copies i)) :=
  total (g c) (Raw B a f i c)

abbrev Edges_Stmt : Prop :=
  ∀ {N S : ℕ} {B : Forest N} {Y : Type} [TopologicalSpace Y]
    {y : Y} {a : ∀ z : Y, Path y z} {f : ∀ i, Fin (B.copies i) → C(ℝ,Y)}
    {E : Matrices B Y},
    Numeric B S → Coupled B a f E → (∃ w : Bases B y, Cap B (outline B a f w)) →
    (∀ i, (order B i).Perm (List.range (B.p i))) →
    (∀ (g : Bases B y) i c, ∃ h : ℕ → Travel y, walk id (pages B a E g i c) =
        outline B a f g i c - ((order B i).map fun b =>
          RudolphSurface7DCollect.move (h b) (names B a E i c b)).sum) →
    ∃ g : Bases B y, Edges B (pages B a E g) (outline B a f g) ∧ Cap B (outline B a f g)

abbrev Initial_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}
    {y : Slice Z A h} {a : ∀ z, Path y z} {f} {k : Type} [Field k],
    Stable G J V → (∀ z, (J z).val.val = Z.proj z.val) → ReadsGraph J V a f →
    0 < G.N → (G.S:k) ≠ 0 → Adjacent J V → Closing V y →
    ∃ P : Handles G.D (Slice Z A h), Patches V P ∧
      Attached P (fun i => {z | (J z).val ∈ range (V i).family.place}) ∧ Sees P k

end Frontier.RudolphSurface7KFinish
end

