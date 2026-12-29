module

public import Frontier.RudolphBookCyclic.Proofs
public import Frontier.RudolphSeamPaths.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate

open Frontier.RudolphSignedBook Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing
open Frontier.RudolphCapPage

open Frontier.RudolphBookScale Frontier.RudolphBookTrace Frontier.RudolphBookSum
open Frontier.RudolphFilled

open Frontier.RudolphBookActual

open Frontier.RudolphBookAnnuli Frontier.RudolphTowers Frontier.RudolphSmoothSigned

open Frontier.RudolphBookNodes Frontier.RudolphMonodromy

open Frontier.RudolphBookCyclic Frontier.RudolphSeamPaths Frontier.RudolphHandlePeriods
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCircle Frontier.RudolphZHolonomy Frontier.RudolphSeamOrbit
namespace Frontier.RudolphBookLoops

variable {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
  {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
  {N : ℕ} {F : Forest N} {i : Fin N} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}

def seam (C : Cut F i R) (r : Radial) (j : Fin (F.copies i)) : C(Circle, Slice Z A h) :=
  ⟨fun z => C.circles (j,z,r),by fun_prop⟩

def based (C : Cut F i R) (r : Radial) (j : Fin (F.copies i)) {y : Slice Z A h}
    (a : Path y (seam C r j 1)) : Path y y :=
  (a.trans (turn.map (seam C r j).continuous)).trans a.symm

/-- Free homotopy holds at every radius with arbitrary basing paths. -/
abbrev Motion_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {N : ℕ} {F : Forest N} {i : Fin N} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (C : Cut F i R) (r : Radial) (y : Slice Z A h)
    (a : ∀ j, Path y (seam C r j 1)) (j : Fin (F.copies i)),
    let k := C.family.slots.step j
    ∃ u : Path y (forward R y),
      ((based C r k (a k)).trans u).Homotopic
        (u.trans ((based C r j (a j)).map (forward R).continuous))

/-- Only the handle partition and based polygon identities are left on
these actual circles. The cycle and homotopy data come from the charts. -/
abbrev Seams_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {N : ℕ} {F : Forest N} {i : Fin N} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (C : Cut F i R) (r : Radial) (P : Handles F (Slice Z A h))
    (a : ∀ j, Path P.home (seam C r j 1)) (pieces : Fin (F.copies i) → List (Fin P.g)),
    (∀ v, (∑ j, (pieces j).count v) = if F.Below i (P.node v) then 1 else 0) →
    (∀ j, word (records (fun v => cls (P.edge v)) (pieces j)) = -cls (based C r j (a j))) →
    ∃ L : Seams P (forward R) i, L.loop = (fun j => based C r j (a j)) ∧
      L.next = C.family.slots.step ∧ L.pieces = pieces

end Frontier.RudolphBookLoops
end
