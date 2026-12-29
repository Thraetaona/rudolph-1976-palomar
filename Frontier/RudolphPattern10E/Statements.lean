module

public import Frontier.RudolphPattern10D.Proofs
public import Frontier.RudolphStage10.Proofs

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
namespace Frontier.RudolphPattern10E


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
open Frontier.RudolphStage10 Frontier.RudolphPattern10A Frontier.RudolphPattern10D
  Frontier.RudolphDown9

abbrev Bundles {n : ℕ} {c : Circle} (p : ℕ) (L : Slots n c) := Σ j, Roots p (L.label j)

def Pairing {n m : ℕ} {c d : Circle} (p : ℕ) (s : ℂ)
    (L : Slots n c) (M : Slots m d) (e : Bundles p L ≃ Fin m) :=
  ∀ a, M.label (e a) = direction s * a.2.val

abbrev Pair_Stmt : Prop :=
  ∀ {n m p : ℕ} {c d : Circle} {s : ℂ} (L : Slots n c) (M : Slots m d),
    (∀ b : Circle, c * (b ^ p) ^ n = d * (direction s * b) ^ m) →
      ∃! e : Bundles p L ≃ Fin m, Pairing p s L M e

def Boundary (G : Diagram K idx pos) {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (V : ∀ i, Cut G.D i R) (δ : RudolphDown9.Slot G.D → C(Circle,↥(trim V))) :=
  Oriented (L := G.D) (fun j c side => RudolphBookLoops.seam (V j) (RudolphRings.rim side) c) δ

abbrev Consecutive_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}
    {γ : Places G ρ ↥A} {δ}, Boundary G V δ →
    ∀ {k : Fin m}, let M := G.rep (idx k)
    ∀ {C : Book (Model M.a ρ M.ts)}, Complete M.m M.a ρ M.ts C → Across G ρ J V γ k C →
    ∀ {xs v t ys}, M.ts = xs ++ v :: t :: ys →
    ∀ {i l}, Mounted G ρ J V γ k xs v i → Mounted G ρ J V γ k (xs ++ [v]) t l →
      let s := step M.a ρ 0 1 (xs ++ [v]) t
      let L := (V l).family.slots
      let P := (V i).family.slots
      let T := model M.a ρ (xs ++ [v])
      let f := fun y => (J y).val
      (∀ c z, At f (γ k) (δ ⟨l,c,false⟩ z).val (resize T s (near t.p t.q (pos k) (L.label c) z))) ∧
      ∃ e : Bundles t.p L ≃ Fin (G.D.copies i), Pairing t.p s L P e ∧
        ∀ a z, At f (γ k) (δ ⟨i,e a,true⟩ z).val
          (T (longitude (pos k) z,(1/4:ℂ)*((direction s * a.2.val : Circle):ℂ))) ∧
          At f (γ k) (δ ⟨i,e a,true⟩ z).val
            (shellAt M.a ρ (xs ++ [v]) t (far (extent s) (pos k) a.2.val z))

end Frontier.RudolphPattern10E
end
