module

public import Frontier.RudolphSpine.Statements
public import Frontier.RudolphOrientedLink.Proofs
public import Frontier.RudolphSeamCriteria.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphOutcome
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
  Frontier.RudolphHeightBoundary Frontier.RudolphTube Frontier.RudolphDiskGluing
  Frontier.RudolphZeroSurgery Frontier.RudolphZZNeat Frontier.RudolphFilled
  Frontier.RudolphShiftHomology Frontier.RudolphCircle Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphMonodromy Frontier.RudolphPageTower Frontier.RudolphMeridianLog
open Frontier.RudolphJoint Frontier.RudolphCapPage
open scoped Topology
noncomputable section

variable {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
open Frontier.RudolphBookSatellite Frontier.RudolphSeamOrbit
open Frontier.RudolphSpine Frontier.RudolphPatternChart Frontier.RudolphBookActual
  Frontier.RudolphBookSum Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphBookAnnuli Frontier.RudolphHandlePeriods Frontier.RudolphSeamPaths

def Arcs {X : Type} [TopologicalSpace X] {A : Set X} {B : RudolphBookGlue.Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    (G : RudolphSmoothSigned.Diagram kn idx pos) (D : Return B.flow Z h (AddMonoidHom.id ℤ) 1 x) : Prop :=
  ∀ l, ∃ C : RudolphBookCyclic.Cut (D := B) G.D l D,
    ∀ P : Handles G.D (Slice Z A h),
      Nonempty (Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) P.home.val) ∧
      ∀ (r : Radial) (a : ∀ j, Path P.home (seam C r j 1)) (pieces : Fin (G.D.copies l) → List (Fin P.g)),
        (∀ v, (∑ j, (pieces j).count v) = if G.D.Below l (P.node v) then 1 else 0) →
        (∀ j, word (records (fun v => cls (P.edge v)) (pieces j)) = -cls (RudolphBookLoops.based C r j (a j))) →
        ∃ L : Seams P (forward D) l, L.loop = (fun j => RudolphBookLoops.based C r j (a j)) ∧
          L.next = C.family.slots.step ∧ L.pieces = pieces

def FromLayout (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
    (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D))
    (W : Fin m → Chart) (A : ∀ k, RudolphBookGlue.Book (Piece W k)) : Prop :=
  ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ},
    Tube d e r → 0 < a → a < r → ∀ (le : full d e a ⊆ K d e a)
    {x : ↥(complement d)} [AddGroup.FG (Travel x)] (t : Path x x),
    Study le t p G.S → ∀ s : Bool, (∀ u, (t u).val = e (1,(a:ℂ) * RudolphMeridian.angle s u)) →
    ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
      {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Layout W e a s P i j →
    ∃ (Q : RudolphBookGlue.Book ↥(RudolphDiskExterior.outer e a))
      (B : RudolphBookGlue.Book ↥(full d e a)), Fits i j A Q ∧ Matches s Q.phase Q.flow ∧
      Capping Q B ∧ History G B ∧ Based t B.phase B.flow ∧
      ∃ (deg : Travel x →+ ℤ) (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
        (m : Meridian deg (cls t)) (reg : Regular deg Z),
      ∃ h, Both Z (AddMonoidHom.id ℤ) h ∧ Reads x B.phase Z h ∧
      ∃ D : Return B.flow Z h (AddMonoidHom.id ℤ) 1 x,
        (RudolphCapCycle.Vanish ↥(page Q.phase) → ∀ c : C₂ (Slice Z (full d e a) h),
          boundary2 c = 0 → RudolphOriented.preserves (D.act 1) c) ∧
        Arcs (B := B) G D ∧ RudolphMeasured.Total (GaloisField p 2) le D ∧
        Refined G v ζ rev le t Z m reg h D

/-- Start with the original disk. The same signed occurrence list is used
for the ambient representative change and for the exterior books. -/
abbrev Outcome_Stmt : Prop :=
  ∀ {n : ℕ} (K : Fin n → Loop) (a : Fin n → ℤ),
    (∀ i, Algebraic (K i)) → (∀ i, ¬ Isotopic (K i) standard) →
    (∀ i j, Isotopic (K i) (K j) → i = j) →
    ∀ {m : ℕ} (idx : Fin m → Fin n) (pos : Fin m → Bool),
    (∀ i, count idx pos i = a i) →
    ∀ k d, HasSum (List.ofFn (occurrence K idx pos)) k → Disk k d →
    (Rudolph ↔ RudolphOrientedLink.BoundaryRudolph) ∧
    ∃ (G : RudolphSmoothSigned.Diagram K idx pos) (p : ℕ) (_ : Fact p.Prime)
      (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D)),
      RudolphLagFinish.Selected G a p ζ rev ∧ Exterior k d p G.S ∧ Cap G a ζ rev ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ),
        (∀ i, let R := G.rep i
          RudolphCableChain.Installed R.m R.a ρ (K i) R.ts standard) ∧
        RudolphImageScope.ImageSum (List.ofFn (RudolphImageScope.signed G ρ)) k ∧
        ∃ W A, Sources G ρ W A ∧ FromLayout G a ζ rev W A

end
end Frontier.RudolphOutcome
