module

public import Frontier.RudolphSurface7FProbe.Proofs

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
namespace Frontier.RudolphSurface7GSignal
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
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


variable {y : Y}

def labels (a : ∀ z : Y, Path y z) (E : ℕ → ℕ → Edge Y) (b c : ℕ) := label a (E b c)

def delta (p C b c : ℕ) : ℤ := if b = p-1 ∧ c = C then p else 0

abbrev Signal_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {y : Y} (a : ∀ z, Path y z)
    (F : C(Y,Circle)) (k : Type) [Field k],
    ∃ (z : closed k Y) (u : Travel y →+ k), Reads z u ∧
      ∀ {p q : ℕ} {f : C(ℝ,Y)} {S : Set Y} {E : ℕ → ℕ → Edge Y},
        Grid p q f S E → ∀ (g : Travel y) (b c : ℕ), c+1 < q →
        ∀ d : ℤ, turnRead F (of (E b c) - of (E 0 c)) = (d:ℝ)*(2*Real.pi) →
          u (glyph q (labels a E) g (b,c)) = d

/-- On the actual page isolate this copy on this node. -/
abbrev Place_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R},
    Stable G J V →
    ∀ {f : ∀ i, Fin (G.D.copies i) → C(ℝ,Slice Z A h)}
      {E : ∀ i, Fin (G.D.copies i) → ℕ → ℕ → Edge (Slice Z A h)},
    (∀ i c, Circuit J (V i) c (f i c)) →
    (∀ i c, Grid (G.D.p i) (G.D.q i) (f i c) {z | (J z).val ∈ range (V i).family.place} (E i c)) →
    ∀ i (a : Fin (G.D.copies i)) (C : Fin (G.D.q i-1)),
    ∃ F : C(Slice Z A h,Circle), ∀ j (d : Fin (G.D.copies j)) b c,
      b < G.D.p j → c+1 < G.D.q j →
      turnRead F (of (E j d b c) - of (E j d 0 c)) =
        ((if (j,d.val) = (i,a.val) then delta (G.D.p i) C b c else 0 : ℤ):ℝ)*(2*Real.pi)

end Frontier.RudolphSurface7GSignal
end

