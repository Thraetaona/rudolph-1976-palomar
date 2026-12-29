module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphJoined8.Proofs
public import Frontier.RudolphLive8.Proofs
public import Frontier.RudolphUnion9.Proofs

@[expose] public section

section
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.RudolphReject10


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


variable {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
open Frontier.RudolphBookSatellite Frontier.RudolphSeamOrbit
open Frontier.RudolphSpine Frontier.RudolphPatternChart Frontier.RudolphBookActual
  Frontier.RudolphBookSum Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphBookAnnuli Frontier.RudolphHandlePeriods Frontier.RudolphSeamPaths

open Frontier.RudolphSmoothSigned Frontier.RudolphCircle
open Frontier.RudolphOutcome Frontier.RudolphRings Frontier.RudolphRevolve
  Frontier.RudolphSeamLift Frontier.RudolphSeamAffine Frontier.RudolphYLine
  Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphSeamCriteria
  Frontier.RudolphLagFinish Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters
  Frontier.RudolphPageH1 Frontier.RudolphStokes Frontier.RudolphSeamExact Frontier.RudolphSeamLines
  Frontier.RudolphAlternative Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphCaps
  Frontier.RudolphPageDual Frontier.RudolphOriented Frontier.RudolphTowers


open Frontier.RudolphDual4Rank Frontier.RudolphDual4Compact Frontier.RudolphAtlas4
open Frontier.RudolphZSurface Frontier.RudolphPlaces
open scoped Classical

open Frontier.RudolphTested Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Rim Frontier.RudolphHandle4Cycles
  Frontier.RudolphBook4Join Frontier.RudolphBook4Model

open Frontier.RudolphLinked Frontier.RudolphBook4Induct Frontier.RudolphResolution

open Frontier.RudolphAscent Frontier.RudolphHandle4Bond Frontier.RudolphHandle4Mounted
  Frontier.RudolphBookScale Frontier.RudolphSignedBook Frontier.RudolphBookTrace

open Frontier.RudolphFusion Frontier.RudolphCounted
  Frontier.RudolphCaps5Actual Frontier.RudolphCaps5Mount Frontier.RudolphMarked5
attribute [local instance] RudolphDefect7.quotientFinite

open Frontier.RudolphLeast9
set_option maxHeartbeats 65000000

abbrev Eliminate_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (Ix G.D)}
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ}
    {le : full d e a ⊆ K d e a} {x : ↥(complement d)} {t : Path x x}
     {deg : Travel x →+ ℤ}
    {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ}
    {m : Meridian deg (cls t)} {reg : Regular deg Z} {h : Z.TotalSpace → ℝ}
    {F : RudolphBookGlue.Book ↥(full d e a)} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {P : Handles G.D (Slice Z (full d e a) h)}
    {E₀ : RudolphHandlePeriods.Tests P (forward D) (GaloisField p 2)}
    {V : ∀ j, RudolphBookCyclic.Cut (D := F) G.D j D} {I : Words V P},
    Least9 (F := F) G v ζ rev le t Z m reg h D P E₀ V I →
    (∀ (δ : RudolphDown9.Slot G.D → C(Circle,↥(trim V)))
      (u : RudolphCaps5Glue.Space δ ≃ₜ RudolphCaps5Glue.Space δ) (time : ℤ),
      RudolphDown9.Oriented (L := G.D)
        (fun j c side => seam (V j) (RudolphRings.rim side) c) δ →
      RudolphAction9.Acts δ (D.act time) u →
        ∃ F₀ : C(RudolphCaps5Glue.Space δ,OnePoint ℂ), RudolphBridge8.Cover F₀ u ∧
          ∀ b, ∃ c, RudolphLabels9.Germ F₀ c (RudolphCaps5Glue.disk δ b)) →
    ∀ i, v i = 0

end Frontier.RudolphReject10
end
end
