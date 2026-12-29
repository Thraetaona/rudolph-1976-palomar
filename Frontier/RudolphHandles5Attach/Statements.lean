module

public import Frontier.RudolphHandles5Recover.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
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
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Attach

open Frontier.RudolphHandles5Rank Frontier.RudolphHandles5Detect
variable {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
  {k : Type} [Field k] {P : Handles D Y} {B : Family D f}

open Frontier.RudolphHandles5Turn Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe

open Frontier.RudolphHandles5Region Frontier.RudolphLocal5

open Frontier.RudolphHandles5Recover Frontier.RudolphLagFinish
variable {A : Fin N → Set Y}

/-- A path out to a handle on its own piece, returning by the inverse path.
No restriction is made on the location of this access path. -/
def Attached (P : Handles D Y) (A : Fin N → Set Y) : Prop :=
  ∀ t : Fin P.g × Bool, ∃ (y : Y) (u : Path P.home y) (l : Path y y),
    (∀ s, l s ∈ A (P.node t.1)) ∧
    ((u.trans l).trans u.symm).Homotopic (P.edge t)

def Sections (B : Family D f) (A : Fin N → Set Y) : Prop :=
  (∀ i, RudolphHandles5Place.Local (B i) (A i)) ∧
  ∀ i j, i ≠ j → Disjoint (A i) (A j)

abbrev Attach_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] {N : ℕ} {D : Forest N}
    {P : Handles D Y} {A : Fin N → Set Y},
    Attached P A → (∀ i j, i ≠ j → Disjoint (A i) (A j)) → Away P A

abbrev Support_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {N S : ℕ} {D : Forest N}
    {f : C(Y,Y)} {U : Family D f} {A : Fin N → Set Y},
    Numeric D S → Sections U A → Supported U A

abbrev Selected_Stmt : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PathConnectedSpace Y]
    {n m p : ℕ} [Fact p.Prime] {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (Ix G.D)}
    {f : C(Y,Y)} {U : Family G.D f} {A : Fin G.N → Set Y},
    Thick (Y × Circle) → Selected G v p ζ rev → Sections U A →
    (∀ i, ∃ w, boundary2 w = RudolphHandle4Cycles.strip (U i)) →
    Supported U A ∧
    ∀ P : Handles G.D Y, P.relation → 2 * P.g ≤ Fintype.card (Crop G.D) →
    Attached P A → Sees P (GaloisField p 2) →
      ∃ T : Tests P f (GaloisField p 2), ∀ z : closed (GaloisField p 2) Y, ∀ i j,
        samples T z i j = readCell (U i) z j

abbrev Empty_Stmt : Prop :=
  ∀ {n m : ℕ} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : Diagram K idx pos} {v : Fin n → ℤ},
    (∀ i, count idx pos i = v i) → (∀ i, v i = 0) ∨ 0 < G.N

end Frontier.RudolphHandles5Attach
end
