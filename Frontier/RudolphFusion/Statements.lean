module

public import Frontier.RudolphAscent.Proofs
public import Frontier.RudolphHandle4Mounted.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFusion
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

structure Basis {Y : Type} [TopologicalSpace Y] {N : ℕ} {L : Forest N} {f : C(Y,Y)}
    (P : Handles L Y) (U : Family L f) : Prop where
  bound : 2 * P.g ≤ Fintype.card (Crop L)
  access : ∀ i, Joined P.home ((U i).edge 0)
  span : ∀ c : C₁ Y, boundary1 c = 0 → c ∈ generated (Set.range (picked U))
  inside : ∀ x : Crop L, picked U x ∈ generated
    {d | ∃ i, P.node i.1 = x.1 ∧ d = FreeAddCommGroup.of (P.edge i).toContinuousMap}

def Build (G : RudolphSmoothSigned.Diagram kn idx pos)
    (W : Fin m → Chart) (A : ∀ k, RudolphBookGlue.Book (Piece W k)) : Prop :=
  ∀ {e : OpenPartialHomeomorph E E} {a : ℝ} {side : Bool}
    {P : Type} [TopologicalSpace P] [CompactSpace P]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}, Layout W e a side P i j →
    ∀ {Q : RudolphBookGlue.Book ↥(RudolphDiskExterior.outer e a)}, Fits i j A Q →
    ∀ {d : Loop} {B : RudolphBookGlue.Book ↥(full d e a)}, Capping Q B →
    ∀ {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ} {h : Z.TotalSpace → ℝ}
      {x : ↥(complement d)} (J : Slice Z (full d e a) h ≃ₜ ↥(page B.phase)),
      (∀ y, (J y).val.val = Z.proj y.val) →
    ∀ D : Return B.flow Z h (AddMonoidHom.id ℤ) 1 x,
      let Y := Slice Z (full d e a) h
      ∃ (U : Family G.D (forward D)) (r : Fin G.N → C(Circle,Y)),
        (∀ j, Located (D := B) (U j) ∧ Companion (D := B) (U j) (r j) ∧
          Function.Injective (r j) ∧ Null (r j) ∧ ∃ w, boundary2 w = RudolphHandle4Cycles.strip (U j)) ∧
        ∀ P : Handles G.D Y, Basis P U → ∀ k : Type, ∀ _ : Field k,
          (Fintype.card (Crop G.D) ≤ Module.finrank k (H1 k Y) ∨ Independent U) →
          ∃ T : RudolphHandlePeriods.Tests P (forward D) k, ∀ z : closed k Y, ∀ i j,
            samples T z i j = readCell (U i) z j

abbrev Build_Stmt : Prop :=
  ∀ {n m : ℕ} {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : RudolphSmoothSigned.Diagram kn idx pos}
    {W : Fin m → Chart} {A : ∀ k, RudolphBookGlue.Book (Piece W k)},
    (∀ j, Strong (A j) (G.rep (idx j)).ts 0) → Build G W A

abbrev Fusion_Stmt : Prop :=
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
          (Binary W (occurrence K idx pos) → SumBook W k) ∧
          (SumBook W k → Supply G a ζ rev W A k d)

end
end Frontier.RudolphFusion
