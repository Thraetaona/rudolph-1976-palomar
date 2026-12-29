module

public import Frontier.RudolphCaps5Aligned.Proofs
public import Frontier.RudolphSplice5Books.Proofs
public import Frontier.RudolphJoin5.Proofs
public import Frontier.RudolphCaps5Open.Proofs
public import Frontier.RudolphThick5.Proofs
public import Frontier.RudolphHandles5Patch.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphBinding5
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

open Frontier.RudolphLinked Frontier.RudolphBook4Induct Frontier.RudolphResolution

open Frontier.RudolphAscent Frontier.RudolphHandle4Bond Frontier.RudolphHandle4Mounted
  Frontier.RudolphBookScale Frontier.RudolphSignedBook Frontier.RudolphBookTrace

open Frontier.RudolphFusion
open Frontier.RudolphCounted Frontier.RudolphCaps5Actual Frontier.RudolphHandles5Attach
  Frontier.RudolphHandles5Patch Frontier.RudolphHandles5Detect

def Binding (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
    (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D))
    (W : Fin m → Chart) (A : ∀ k, RudolphBookGlue.Book (Piece W k))
    (k d : Loop) : Prop :=
  ∃ d' e r, Neat k d' ∧ Set.EqOn d' d circle1 ∧ Tube d' e r ∧
    ∀ᶠ a in 𝓝[>] (0:ℝ),
      0 < a ∧ a < r ∧ Slopes e a ∧
      ∃ (le : full d' e a ⊆ K d' e a) (x : ↥(K d' e a)),
        x.val ∈ rim d' ∩ full d' e a ∧ x.val.val = e (1,(a : ℂ)) ∧
        ∃ (s : Bool) (S : Set E) (_ : CompactSpace ↥S)
          (i : C(PiecesOf W,E)) (j : C(↥S × Circle,E)) (t : Path x x)
          (Q : RudolphBookGlue.Book ↥(RudolphDiskExterior.outer e a)),
          Layout W e a s ↥S i j ∧ Fits i j A Q ∧ Matches s Q.phase Q.flow ∧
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
              Counted (F := B) G v ζ rev le t' Z m reg h D ∧
              ∃ V : ∀ i, Cut (D := B) G.D i D, RudolphCaps5Select.Stable G J V ∧
              RudolphCaps5Open.Two (trim V) ∧
              let sites := fun i => {y : Y | (J y).val ∈ Set.range (V i).family.place}
              ∃ (U : Family G.D (forward D)) (r : Fin G.N → C(Circle,Y)),
                (∀ j, Located (D := B) (U j) ∧ Companion (D := B) (U j) (r j) ∧
                  Function.Injective (r j) ∧ Null (r j) ∧ ∃ w, boundary2 w = RudolphHandle4Cycles.strip (U j)) ∧
                Sections U sites ∧ RudolphHandles5Rank.Placed U ∧ Independent U ∧
                (∀ P : Handles G.D Y, Basis P U → ∀ k : Type, ∀ _ : Field k,
                  ∃ T : RudolphHandlePeriods.Tests P (forward D) k, ∀ z : closed k Y, ∀ i j,
                    samples T z i j = readCell (U i) z j) ∧
                ∀ P : Handles G.D Y, Patches V P → Attached P sites → Sees P (GaloisField p 2) →
                  ∃ Q : Handles G.D Y, Q.relation ∧ Nonempty (Words V Q) ∧
                  ∃ T : RudolphHandlePeriods.Tests Q (forward D) (GaloisField p 2),
                    ∀ z : closed (GaloisField p 2) Y, ∀ i j, samples T z i j = readCell (U i) z j

abbrev Exhibit_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (RudolphXPage.Ix G.D)}
    {W : Fin m → Chart} {A : ∀ k, RudolphBookGlue.Book (Piece W k)} {k d : Loop},
    ∀ {xs : List Loop}, Selected G v p ζ rev → HasSum xs k →
    RudolphCaps5Aligned.Exhibit G v ζ rev W A k d → Binding G v ζ rev W A k d

abbrev Bound_Stmt : Prop :=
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
        ∃ W A, Sources G ρ W A ∧ Build G W A ∧ Mounted G a ζ rev W A ∧
          (∀ j, SmoothChart (W j) ∧ RudolphBook4Graph.Independent (occurrence K idx pos j) (W j)) ∧
          Binary W (occurrence K idx pos) ∧ SumBook W k ∧
          RudolphSplice5Books.Reindexed W (occurrence K idx pos) ∧
          Supply G a ζ rev W A k d ∧ Binding G a ζ rev W A k d

end
end Frontier.RudolphBinding5
