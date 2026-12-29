module

public import Frontier.RudolphSurface7HPanel.Proofs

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
namespace Frontier.RudolphSurface7IWall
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
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


def Child (B : Forest N) (i j : Fin N) :=
  B.root j = B.root i ∧ B.copies i < B.copies j ∧
    B.copies j = B.copies i * B.p i ∧ (∀ k, B.Below k j → k ≠ j → B.Below k i)

def lon (s : Bool) : C(Circle,Circle) := ⟨longitude s, by cases s;exact continuous_inv;exact continuous_id⟩

def key (p : ℕ) (v : ℝ) (b : ℕ) := cis ((v+b+1)/p)

/-- Only *free* homotopies in the page. A fixed twist of the transverse phase
is allowed for each collar, with no index matching or paths prescribed. -/
def Adjacent (J : Slice Z A h ≃ₜ ↥(page D.phase)) (V : ∀ i, Cut B i R) :=
  ∀ i,
    ((∀ j, B.Below i j → j = i) ∧
      ∀ c v, cis v = (V i).family.slots.label c → ∀ b, b < B.p i →
      ∀ r, Rim J (V i) v b r → ∃ z, r.Homotopic (ContinuousMap.const Circle z)) ∨
    ∃ j, Child B i j ∧ ∃ τ : Circle,
      ∀ c v, cis v = (V i).family.slots.label c → ∀ b, b < B.p i →
      ∃ d, (V j).family.slots.label d = τ * key (B.p i) v b ∧
      ∀ r, Rim J (V i) v b r →
        (r.comp (lon (B.positive (B.root i)))).Homotopic (seam (V j) inner d)

def Closing (V : ∀ i, Cut B i R) (y : Slice Z A h) :=
  ∃ d : ∀ i c, Path y (seam (V i) inner c 1),
    Cap B (fun i c => -cls (RudolphBookLoops.based (V i) inner c (d i c)))

def Free {Q : Type} [AddGroup Q] (x y : Q) := ∃ g, x = RudolphSurface7DCollect.move g y

def Raw (B : Forest N) {y : Y} (a : ∀ z : Y, Path y z)
    (f : ∀ i, Fin (B.copies i) → C(ℝ,Y)) (i : Fin N) (c : Fin (B.copies i)) :=
  -orient (B.positive (B.root i)) (route a (f i c) (B.p i*B.q i))

def Coupled (B : Forest N) {y : Y} (a : ∀ z : Y, Path y z)
    (f : ∀ i, Fin (B.copies i) → C(ℝ,Y)) (E : Matrices B Y) :=
  ∀ i, ((∀ j, B.Below i j → j = i) ∧ ∀ c b, b < B.p i → names B a E i c b = 0) ∨
    ∃ j, Child B i j ∧
    ∃ e : (Fin (B.copies i) × Fin (B.p i)) ≃ Fin (B.copies j),
      ∀ c b, Free (names B a E i c b.val) (Raw B a f j (e (c,b)))

abbrev Slot_Stmt : Prop :=
  ∀ {p n m : ℕ}, 0 < p → m = n*p → ∀ (v : Fin n → ℝ),
    Function.Injective (fun c => cis (v c)) →
    ∀ (τ : Circle) (w : Fin m → Circle) (d : Fin n → Fin p → Fin m),
    (∀ c b, w (d c b) = τ * key p (v c) b) →
      Function.Bijective (fun x : Fin n × Fin p => d x.1 x.2)

abbrev Wall_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}
    {y : Slice Z A h} {a : ∀ z, Path y z} {f} {E},
    ReadsGraph J V a f → Display J V a f E → Adjacent J V → Closing V y →
      Coupled G.D a f E ∧ ∃ w : Bases G.D y, Cap G.D (outline G.D a f w)

end Frontier.RudolphSurface7IWall
end

