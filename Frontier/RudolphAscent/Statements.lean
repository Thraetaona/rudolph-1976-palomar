module

public import Frontier.RudolphLinked.Proofs
public import Frontier.RudolphBook4Induct.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphAscent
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

def Supply (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
    (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D))
    (W : Fin m → Chart) (A : ∀ k, RudolphBookGlue.Book (Piece W k))
    (k d : Loop) : Prop :=
  ∃ d' e r, Neat k d' ∧ Set.EqOn d' d circle1 ∧ Tube d' e r ∧
    ∀ᶠ a in 𝓝[>] (0:ℝ),
      0 < a ∧ a < r ∧ Slopes e a ∧ IsCompact (K d' e a) ∧ IsCompact (full d' e a) ∧
      ∃ (le : full d' e a ⊆ K d' e a) (x : ↥(K d' e a)), x.val ∈ rim d' ∩ full d' e a ∧
        x.val.val = e (1,(a : ℂ)) ∧
        (∀ s : Bool, ∃ t : Path x x,
          (∀ u, (t u).val.val = e (1,(a : ℂ) * RudolphMeridian.angle s u)) ∧
          Study le (t.map continuous_subtype_val) p G.S ∧
          ∀ Q : RudolphBookGlue.Book ↥(RudolphDiskExterior.outer e a),
            Matches s Q.phase Q.flow → Linked G v ζ rev le (t.map continuous_subtype_val) Q) ∧
        ∃ (s : Bool) (S : Set E) (_ : CompactSpace ↥S)
          (i : C(PiecesOf W,E)) (j : C(↥S × Circle,E)) (t : Path x x)
          (Q : RudolphBookGlue.Book ↥(RudolphDiskExterior.outer e a)),
          Layout W e a s ↥S i j ∧ Fits i j A Q ∧ Matches s Q.phase Q.flow ∧
          (∀ u, (t u).val.val = e (1,(a : ℂ) * RudolphMeridian.angle s u)) ∧
          Linked G v ζ rev le (t.map continuous_subtype_val) Q ∧
          ∀ B : RudolphBookGlue.Book ↥(full d' e a), Capping Q B → History G B

abbrev Supply_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (RudolphXPage.Ix G.D)}
    {ρ : ℝ} {W : Fin m → Chart} {A : ∀ k, RudolphBookGlue.Book (Piece W k)}
    {xs : List Loop} {k d : Loop},
    Selected G v p ζ rev → Exterior k d p G.S → Cap G v ζ rev → Sources G ρ W A →
    HasSum xs k → SumBook W k → Supply G v ζ rev W A k d

abbrev Ascent_Stmt : Prop :=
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
        ∃ W A, Sources G ρ W A ∧ Mounted G a ζ rev W A ∧
          (∀ j, SmoothChart (W j) ∧ RudolphBook4Graph.Independent (occurrence K idx pos j) (W j)) ∧
          (Binary W (occurrence K idx pos) → SumBook W k) ∧
          (SumBook W k → Supply G a ζ rev W A k d)

end
end Frontier.RudolphAscent
