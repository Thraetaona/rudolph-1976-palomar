module

public import Frontier.RudolphSurface7GSignal.Proofs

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
namespace Frontier.RudolphSurface7HPanel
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
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


abbrev Matrices (B : Forest N) (Y : Type) [TopologicalSpace Y] :=
  ∀ i, Fin (B.copies i) → ℕ → ℕ → Edge Y

abbrev Bases (B : Forest N) {Y : Type} [TopologicalSpace Y] (y : Y) :=
  ∀ i, Fin (B.copies i) → Travel y

def pages (B : Forest N) {y : Y} (a : ∀ z : Y, Path y z)
    (E : Matrices B Y) (g : Bases B y) : Roads B y :=
  fun i c => script (B.p i) (B.q i) (labels a (E i c)) (g i c) (B.positive (B.root i))

def names (B : Forest N) {y : Y} (a : ∀ z : Y, Path y z) (E : Matrices B Y)
    (i : Fin N) (c : Fin (B.copies i)) (b : ℕ) :=
  -orient (B.positive (B.root i)) (row (B.q i) (labels a (E i c)) b)

def order (B : Forest N) (i : Fin N) := outer (B.p i) (B.q i) (B.positive (B.root i))

def Display (J : Slice Z A h ≃ₜ ↥(page D.phase)) (V : ∀ i, Cut B i R)
    {y : Slice Z A h} (a : ∀ z, Path y z)
    (f : ∀ i, Fin (B.copies i) → C(ℝ,Slice Z A h)) (E : Matrices B (Slice Z A h)) :=
  ∀ i c, Grid (B.p i) (B.q i) (f i c) {z | (J z).val ∈ range (V i).family.place} (E i c) ∧
    ∃ v, cis v = (V i).family.slots.label c ∧ ∀ b : ℕ,
      ∃ (r : C(Circle,Slice Z A h)) (d : Path y (r 1)),
      Rim J (V i) v b r ∧ Null r ∧ Function.Injective r ∧
      cls ((d.trans (RudolphCircle.turn.map r.continuous)).trans d.symm) =
        row (B.q i) (labels a (E i c)) b

def Impact (B : Forest N) {y : Y} (L : Roads B y) (k : Type) [Field k] :=
  ∃ (z w : closed k Y) (u v : Travel y →+ k),
    RudolphSurface6CPaths.Reads z u ∧ RudolphSurface6CPaths.Reads w v ∧ Costs B L u v ≠ 0

abbrev Local_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {p q : ℕ} {f : C(ℝ,Y)} {S : Set Y}
    {E : ℕ → ℕ → Edge Y}, 0 < p → 0 < q → p.Coprime q → Grid p q f S E →
    ∀ {y : Y} (a : ∀ z, Path y z) (g : Travel y) (s : Bool),
    let L := script p q (labels a E) g s
    Local S L ∧ Paired L ∧ L.length = 2*((p-1)*(q-1))

abbrev Panel_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}
    {y : Slice Z A h} {a : ∀ z, Path y z} {f},
    Stable G J V → (∀ z, (J z).val.val = Z.proj z.val) → ReadsGraph J V a f →
    ∃ E : Matrices G.D (Slice Z A h), Display J V a f E ∧
      (∀ i, (order G.D i).Perm (List.range (G.D.p i))) ∧
      ∀ g : Bases G.D y,
        Good G.D (fun i => {z | (J z).val ∈ range (V i).family.place}) (pages G.D a E g) ∧
        (∀ i c, ∃ h : ℕ → Travel y,
          walk id (pages G.D a E g i c) = outline G.D a f g i c -
            ((order G.D i).map fun b => RudolphSurface7DCollect.move (h b) (names G.D a E i c b)).sum) ∧
        (0 < G.N → ∀ k : Type, ∀ _ : Field k, (G.S:k) ≠ 0 → Impact G.D (pages G.D a E g) k)

end Frontier.RudolphSurface7HPanel
end

