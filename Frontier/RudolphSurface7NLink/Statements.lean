module

public import Frontier.RudolphSurface7MTower.Proofs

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
namespace Frontier.RudolphSurface7NLink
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

open Frontier.RudolphSurface7LBand Frontier.RudolphSurface7MTower
  Frontier.RudolphBookNest Frontier.RudolphBookBasis Frontier.RudolphBookSatellite
  Frontier.RudolphSmoothProfile Frontier.RudolphSurface7KFinish
variable {U : Chart} {F : Book ↥(outside U (1/4))} {e : C(↥(outside U (1/4)),↥A)}

open Frontier.RudolphSmoothBranch


def Lands (e : C(↥(outside U (1/4)),↥A)) (x : ↥A) (v : E) :=
  ∃ y, y.val = v ∧ x = e y

def ExactChart (C : Cut B i R) (e : C(↥(outside U (1/4)),↥A)) (T : Chart) :=
  ∀ w, Lands e (C.family.place w) (T w.val)

def shellAt (a : ℕ → ℂ) (ρ : ℝ) (xs : List Stage) (t : Stage) :=
  resize (nest a ρ 0 1 xs initial) (step a ρ 0 1 xs t)

def Located (V : ∀ i, Cut B i R) :=
  ∀ i, ∃ (a : ℕ → ℂ) (ρ : ℝ) (xs : List Stage) (t : Stage) (ys : List Stage)
    (F : Book ↥(outside (model a ρ (xs ++ t::ys)) (1/4)))
    (e : C(↥(outside (model a ρ (xs ++ t::ys)) (1/4)),↥A)), ∃ b label,
    (∀ u v, F.phase u = F.phase v → D.phase (e u) = D.phase (e v)) ∧
    Core F ∧ ChainSites a ρ 0 1 initial F (xs ++ t::ys) b label univ ∧
    ExactChart (V i) e (shellAt a ρ xs t) ∧
    ((xs = [] ∧ ∀ j, B.Below i j → j = i) ∨
      ∃ j, Child B i j ∧ ∃ ws u, xs = ws ++ [u] ∧ B.p j = u.p ∧ B.q j = u.q ∧
        ExactChart (V j) e (shellAt a ρ ws u))

abbrev Adjacent_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R},
    Stable G J V → Located V → Adjacent J V

abbrev Initial_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}
    {y : Slice Z A h} {a : ∀ z, Path y z} {f} {k : Type} [Field k],
    Stable G J V → (∀ z, (J z).val.val = Z.proj z.val) → ReadsGraph J V a f →
    0 < G.N → (G.S:k) ≠ 0 → Located V → Closing V y →
    ∃ P : Handles G.D (Slice Z A h), Patches V P ∧
      Attached P (fun i => {z | (J z).val ∈ range (V i).family.place}) ∧ Sees P k

end Frontier.RudolphSurface7NLink
end

