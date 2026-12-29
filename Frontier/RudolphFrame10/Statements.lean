module

public import Frontier.RudolphWalls10.Proofs
public import Frontier.RudolphPattern10C.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphFrame10


open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology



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


open Frontier.RudolphHandles5Cover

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

open Frontier.RudolphTrace Frontier.RudolphCapPage Frontier.RudolphBookAnnuli
  Frontier.RudolphBookSlots Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphCaps5Actual

open Frontier.RudolphXTurn

open Frontier.RudolphCaps5Site Frontier.RudolphRings

open Frontier.RudolphCaps5Cuts

open Frontier.RudolphCaps5Band
open Complex Frontier.RudolphSurface7LBand
open Frontier.RudolphSurface7MTower Frontier.RudolphSurface7OBelt
open Frontier.RudolphCaps5Sweep

open Frontier.RudolphSurface7PSweep Frontier.RudolphSurface7NLink

open Frontier.RudolphSurface7QSigned Frontier.RudolphCaps5Confine

open Frontier.RudolphSurface7RSites Frontier.RudolphSurface7IWall
  Frontier.RudolphSurface7NLink
variable {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphCaps5Trim Frontier.RudolphCaps5Select Frontier.RudolphSurface7SIndex


open Frontier.RudolphSurface7TSelect Frontier.RudolphLine8 Frontier.RudolphRoot8
open Frontier.RudolphAlign10 Frontier.RudolphWide9 Frontier.RudolphTower9



open Frontier.RudolphStage10 Frontier.RudolphWalls10
  Frontier.RudolphPattern10A Frontier.RudolphPattern10B Frontier.RudolphPattern10C
open Frontier.RudolphCaps5Glue (Disc edge)


def Prepared (G : Diagram K idx pos) (ρ : ℝ)
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) (V : ∀ i, Cut G.D i R) (γ : Places G ρ ↥A) :=
  AtCuts G ρ J V γ ∧
  (∀ k, Function.Injective (γ k)) ∧ (∀ k j u v, γ k u = γ j v → k = j) ∧
  ∀ k, let M := G.rep (idx k)
    ∃ C : Book (Model M.a ρ M.ts), Complete M.m M.a ρ M.ts C ∧
    (∀ w, D.phase (γ k w) = C.phase w) ∧
    ∀ t w, D.flow.go (t,γ k w) = γ k (C.flow.go (t,w))

def Reaches {G : Diagram K idx pos} {ρ : ℝ}
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) (γ : Places G ρ ↥A)
    (k : Fin m) (w : E) (y : Slice Z A h) :=
  ∃ v, v.val = w ∧ (J y).val = γ k v

def Travels {G : Diagram K idx pos} {ρ : ℝ}
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) (V : ∀ i, Cut G.D i R)
    (γ : Places G ρ ↥A) (k : Fin m) (w : E) (f : ℝ → E) :=
  ∃ y ∈ trim V, Reaches (G := G) (ρ := ρ) J γ k w y ∧
    (∀ y', Reaches (G := G) (ρ := ρ) J γ k w y' → y' = y) ∧
    (∀ t, ∃ u, u.val = f t ∧ D.flow.go (t,(J y).val) = γ k u) ∧
    ∀ z : ℤ, Reaches (G := G) (ρ := ρ) J γ k (f z) (R.act z y)

abbrev Prepare_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {ρ : ℝ}
    {W : Fin m → Chart} {A : ∀ k, Book (Piece W k)} {i : C(PiecesOf W,E)}
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ} {B : Book ↥(full d e a)}
    {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ} {h : Z.TotalSpace → ℝ}
    {x : ↥(complement d)} {R : Return B.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z (full d e a) h ≃ₜ ↥(page B.phase)} {V : ∀ l, Cut G.D l R}
    {γ : Places G ρ ↥(full d e a)},
    Function.Injective i → OnLayout G ρ A i B γ → AtCuts G ρ J V γ → Prepared G ρ J V γ

abbrev Trim_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R} {γ : Places G ρ ↥A},
    Prepared G ρ J V γ → ∀ k y w, Reaches (G := G) (ρ := ρ) J γ k w y →
    let M := G.rep (idx k)
    y ∈ trim V ↔
      w ∈ outside initial (1/4) ∨ w ∈ closedTube M.a ρ M.ts ∨ w ∈ strips M.a ρ M.ts

abbrev Rigid_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R} {γ : Places G ρ ↥A},
    Prepared G ρ J V γ → (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ k, let M := G.rep (idx k)
    ∀ xs t ys, M.ts = xs ++ t :: ys →
    let T := shellAt M.a ρ xs t
    let r := height M.a ρ xs t
    ∀ l, Assigned G k t l →
      let L := (V l).family.slots
      (∀ c u, u ∈ sheet r t.p t.q (L.label c) →
        Travels J V γ k (T u) (fun v => T (spin t.p t.q (v/t.after) u))) ∧
      ∀ y u, u ∈ rigid r t.p t.q → Reaches (G := G) (ρ := ρ) J γ k (T u) y →
        y ∈ trim V ∧ ∃! c, u ∈ sheet r t.p t.q (L.label c)

abbrev Initial_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R} {γ : Places G ρ ↥A},
    Prepared G ρ J V γ → (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ k, let M := G.rep (idx k)
    ∀ t ys, M.ts = t :: ys →
    let s := step M.a ρ 0 1 [] t
    let σ := pos k
    ∀ l, Assigned G k t l →
      let L := (V l).family.slots
      (∀ c (b : Circle), b^t.p = L.label c → ∀ z : Disc,
        Travels J V γ k (start σ (direction s*b) z)
          (fun v => start σ (direction s*(cis ((v/t.after)/t.p)*b))
            (RudolphCaps5Glue.spin (farShift t.q σ (v/t.after)) z))) ∧
      ∀ y w, w ∈ outside initial (1/4) → Reaches (G := G) (ρ := ρ) J γ k w y →
        y ∈ trim V ∧ ∃ c b z, b^t.p = L.label c ∧ w = start σ (direction s*b) z

end Frontier.RudolphFrame10
end
