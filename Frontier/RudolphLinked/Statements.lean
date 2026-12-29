module

public import Frontier.RudolphTested.Statements
public import Frontier.RudolphSlit.Proofs
public import Frontier.RudolphHandle4Rim.Proofs
public import Frontier.RudolphBook4Signs.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphLinked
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

set_option maxHeartbeats 1200000 in
def Linked (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
    (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D))
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ}
    (le : full d e a ⊆ K d e a) {x : ↥(complement d)} (t : Path x x)
    (Q : RudolphBookGlue.Book ↥(RudolphDiskExterior.outer e a)) : Prop :=
  RudolphCapCycle.Vanish ↥(page Q.phase) ∧
  ∃ B : RudolphBookGlue.Book ↥(full d e a),
    Capping Q B ∧ Based t B.phase B.flow ∧
    ∃ (deg : Travel x →+ ℤ) (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
      (m : Meridian deg (cls t)) (reg : Regular deg Z),
      let k := GaloisField p 2
      (Oriented (inside Z.proj (K d e a) (full d e a))
        (RudolphDual4Cover.turns reg (K d e a) 1) → Enough k (sub Z.proj le)) ∧
      ∃ h, Both Z (AddMonoidHom.id ℤ) h ∧ Reads x B.phase Z h ∧
        ∃ (J : Slice Z (full d e a) h ≃ₜ ↥(page B.phase))
          (D : Return B.flow Z h (AddMonoidHom.id ℤ) 1 x),
          let Y := Slice Z (full d e a) h
          (∀ y, (J y).val.val = Z.proj y.val) ∧
          (∀ c : C₂ Y, boundary2 c = 0 → RudolphOriented.preserves (D.act 1) c) ∧
          Tested (F := B) G v ζ rev le t Z m reg h D ∧
          (History G B →
            (∀ j, Nonempty (RudolphBookCyclic.Cut (D := B) G.D j D)) ∧
            ∃ (U : Family G.D (forward D)) (r : Fin G.N → C(Circle,Y)),
              (∀ j, Located (D := B) (U j) ∧ Companion (D := B) (U j) (r j) ∧
                Function.Injective (r j) ∧ (Null (r j) → ∃ w, boundary2 w = RudolphHandle4Cycles.strip (U j))) ∧
              ∀ P : Handles G.D Y, Ranges P U →
                (Fintype.card (Crop G.D) ≤ Module.finrank k (H1 k Y) ∨ Independent U) →
                ∃ T : RudolphHandlePeriods.Tests P (forward D) k, ∀ z : closed k Y, ∀ i j,
                  samples T z i j = readCell (U i) z j)

abbrev Link_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (RudolphXPage.Ix G.D)},
    Selected G v p ζ rev → Cap G v ζ rev →
    ∀ {xs : List Loop} {k d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ},
    HasSum xs k → Disk k d → Tube d e r → 0 < a → a < r → ∀ (le : full d e a ⊆ K d e a)
    {x : ↥(complement d)} [AddGroup.FG (Travel x)] (t : Path x x),
    Study le t p G.S → ∀ s : Bool, (∀ u, (t u).val = e (1,(a:ℂ) * RudolphMeridian.angle s u)) →
    ∀ Q : RudolphBookGlue.Book ↥(RudolphDiskExterior.outer e a),
    Matches s Q.phase Q.flow → Linked G v ζ rev le t Q

end
end Frontier.RudolphLinked
