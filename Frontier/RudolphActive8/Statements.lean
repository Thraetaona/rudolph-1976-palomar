module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphDisk8.Proofs
public import Frontier.RudolphOrder8.Proofs
public import Frontier.RudolphRoot8.Proofs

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
namespace Frontier.RudolphActive8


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


open Frontier.RudolphTested Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Rim Frontier.RudolphHandle4Cycles
  Frontier.RudolphBook4Join Frontier.RudolphBook4Model

open Frontier.RudolphLinked Frontier.RudolphBook4Induct Frontier.RudolphResolution

open Frontier.RudolphAscent Frontier.RudolphHandle4Bond Frontier.RudolphHandle4Mounted
  Frontier.RudolphBookScale Frontier.RudolphSignedBook Frontier.RudolphBookTrace

open Frontier.RudolphFusion
open Frontier.RudolphCounted Frontier.RudolphCaps5Actual Frontier.RudolphHandles5Attach
  Frontier.RudolphHandles5Patch Frontier.RudolphHandles5Detect


set_option maxHeartbeats 6600000


def Issued (G : RudolphSmoothSigned.Diagram kn idx pos) (ρ : ℝ)
    (W : Fin m → Chart) (A : ∀ k, RudolphBookGlue.Book (Piece W k)) :=
  ∀ k, RudolphCord8.Attached (pos k) (G.rep (idx k)).a ρ (G.rep (idx k)).ts (A k)

def Active (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
    (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D))
    (W : Fin m → Chart) (A : ∀ k, RudolphBookGlue.Book (Piece W k))
    (k d : Loop) (ρ : ℝ) : Prop :=
  ∃ d' e r, Neat k d' ∧ Set.EqOn d' d circle1 ∧ Tube d' e r ∧
    ∀ᶠ a in 𝓝[>] (0:ℝ),
      0 < a ∧ a < r ∧ Slopes e a ∧
      ∃ (le : full d' e a ⊆ K d' e a) (x : ↥(K d' e a)),
        x.val ∈ rim d' ∩ full d' e a ∧ x.val.val = e (1,(a : ℂ)) ∧
        ∃ (s : Bool) (S : Set E) (_ : CompactSpace ↥S)
          (i : C(PiecesOf W,E)) (j : C(↥S × Circle,E)) (t : Path x x)
          (Q : RudolphBookGlue.Book ↥(RudolphDiskExterior.outer e a)),
          Layout W e a s ↥S i j ∧ RudolphGate8.Linked W e a s i j ∧ Fits i j A Q ∧ Matches s Q.phase Q.flow ∧
          (∀ u, (t u).val.val = e (1,(a : ℂ) * RudolphMeridian.angle s u)) ∧
          RudolphCapCycle.Vanish ↥(page Q.phase) ∧
          let t' := t.map continuous_subtype_val
          ∃ B : RudolphBookGlue.Book ↥(full d' e a),
            Capping Q B ∧ History G B ∧ Based t' B.phase B.flow ∧
            ∃ (deg : Travel x.val →+ ℤ) (Z : FiberBundleCore ↥(complement d') ↥(complement d') ℤ)
              (m : Meridian deg (cls t')) (reg : Regular deg Z),
            ∃ h, Both Z (AddMonoidHom.id ℤ) h ∧ Reads x.val B.phase Z h ∧
            ∃ (J : Slice Z (full d' e a) h ≃ₜ ↥(page B.phase))
              (D : Return B.flow Z h (AddMonoidHom.id ℤ) 1 x.val),
              let Y := Slice Z (full d' e a) h
              (∀ y, (J y).val.val = Z.proj y.val) ∧
              (∀ c : C₂ Y, boundary2 c = 0 → RudolphOriented.preserves (D.act 1) c) ∧
              RudolphCensus5.Census5 (F := B) G v ζ rev le t' Z m reg h D ∧
              ∃ V : ∀ i, Cut (D := B) G.D i D, RudolphCaps5Select.Stable G J V ∧
              RudolphSurface7TSelect.Captured G ρ J V ∧ RudolphSurface7IWall.Adjacent J V ∧
              (∀ k : ℕ, RudolphSplit6.Split (trim V) (D.act k)) ∧
              (∀ k : ℕ, RudolphReturn7J.Polar (trim V) (D.act k)) ∧
              RudolphCaps5Open.Two (trim V) ∧ RudolphOrbit5.Calculus (trim V) ∧
              let sites := fun i => {y : Y | (J y).val ∈ Set.range (V i).family.place}
              ∃ (U : Family G.D (forward D)) (r : Fin G.N → C(Circle,Y)),
                (∀ j, Located (D := B) (U j) ∧ Companion (D := B) (U j) (r j) ∧
                  Function.Injective (r j) ∧ Null (r j) ∧ ∃ w, boundary2 w = RudolphHandle4Cycles.strip (U j)) ∧
                Sections U sites ∧ RudolphHandles5Rank.Placed U ∧ Independent U ∧
                (∀ P : Handles G.D Y, Basis P U → ∀ k : Type, ∀ _ : Field k,
                  ∃ T : RudolphHandlePeriods.Tests P (forward D) k, ∀ z : closed k Y, ∀ i j,
                    samples T z i j = readCell (U i) z j) ∧
                ∃ (y : Y) (paths : ∀ z, Path y z) (f : ∀ i, Fin (G.D.copies i) → C(ℝ,Y)),
                  RudolphSurface6LGraph.ReadsGraph J V paths f ∧
                  RudolphSurface7IWall.Closing V y ∧ ((∀ i, v i = 0) ∨
                    ∃ P Q : Handles G.D Y, Patches V P ∧ Attached P sites ∧ Sees P (GaloisField p 2) ∧ Q.relation ∧
                      ∃ (T : RudolphHandlePeriods.Tests Q (forward D) (GaloisField p 2)) (I : Words V Q),
                        (∀ z : closed (GaloisField p 2) Y, ∀ i j, samples T z i j = readCell (U i) z j) ∧
                        RudolphDefect7.Defect7 (F := B) G v ζ rev le t' Z m reg h D Q T V I)

abbrev Active_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (RudolphXPage.Ix G.D)}
    {W : Fin m → Chart} {A : ∀ k, RudolphBookGlue.Book (Piece W k)} {k d : Loop},
    ∀ {ρ : ℝ} {xs : List Loop},
    (∀ i j, Isotopic (kn i) (kn j) → i = j) →
    (∀ i, count idx pos i = v i) → Selected G v p ζ rev → Exterior k d p G.S → Cap G v ζ rev → Sources G ρ W A →
    Issued G ρ W A →
    (∀ k, RudolphReturn7F.Rotational (A k) (RudolphHandles5Socket.faceSet (W k) (1/4))) →
    HasSum xs k → RudolphForest8.Grove W k → Active G v ζ rev W A k d ρ


end Frontier.RudolphActive8
end
