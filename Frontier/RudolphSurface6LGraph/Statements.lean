module

public import Frontier.RudolphSurface6KPath.Proofs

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
namespace Frontier.RudolphSurface6LGraph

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
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}



def Circuit (J : Slice Z A h ≃ₜ ↥(page D.phase)) (C : Cut B i R)
    (c : Fin (B.copies i)) (f : C(ℝ,Slice Z A h)) : Prop :=
  ∃ v, cis v = C.family.slots.label c ∧
    ∀ (j : ℕ) (t : I), ∃ w, w.val = RudolphSurface6IArc.segment (B.p i) (B.q i) v j t ∧
      (J (step f j t)).val = C.family.place w

def outline (B : Forest N) {Y : Type} [TopologicalSpace Y] {y : Y}
    (a : ∀ z : Y, Path y z) (f : ∀ i, Fin (B.copies i) → C(ℝ,Y))
    (g : ∀ i, Fin (B.copies i) → Travel y) (i : Fin N) (c : Fin (B.copies i)) :=
  g i c - orient (B.positive (B.root i)) (route a (f i c) (B.p i * B.q i)) - g i c

def ReadsGraph (J : Slice Z A h ≃ₜ ↥(page D.phase)) (V : ∀ i, Cut B i R)
    {y : Slice Z A h} (a : ∀ z, Path y z) (f : ∀ i, Fin (B.copies i) → C(ℝ,Slice Z A h)) :=
  (∀ i c, Circuit J (V i) c (f i c)) ∧
  ∀ (g : ∀ i, Fin (B.copies i) → Travel y),
    ∃ b : ∀ i c, Path y (seam (V i) inner c 1),
      ∀ i c, -cls (RudolphBookLoops.based (V i) inner c (b i c)) = outline B a f g i c

abbrev Graph_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}, Stable G J V →
    ∀ {y : Slice Z A h} (a : ∀ z, Path y z), ∃ f, ReadsGraph J V a f

abbrev Drawing_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X}
    {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {N : ℕ} {B : Forest N} {V : ∀ i, Cut B i R}
    {sites : Fin N → Set (Slice Z A h)} {U : Family B (forward R)}
    {y : Slice Z A h} {a : ∀ z, Path y z} {f}, ReadsGraph J V a f →
    ∀ {g : ∀ i, Fin (B.copies i) → Travel y} {L : Roads B y},
    Good B sites L → Interlace U sites L → Edges B L (outline B a f g) →
    Cap B (outline B a f g) → Drawing V sites U

end Frontier.RudolphSurface6LGraph
end

