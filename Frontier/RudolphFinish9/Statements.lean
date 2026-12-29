module

public import Frontier.RudolphLimit9.Proofs
public import Frontier.RudolphConnector9J.Proofs
public import Frontier.RudolphTower9.Proofs

@[expose] public section


section
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.RudolphLeast9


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


set_option maxHeartbeats 20000000
def Least9 (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
    (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D))
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ}
    (le : full d e a ⊆ K d e a) {x : ↥(complement d)} (t : Path x x)
    {deg : Travel x →+ ℤ} (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
    (m : Meridian deg (cls t)) (reg : Regular deg Z) (h : Z.TotalSpace → ℝ)
    {F : RudolphBookGlue.Book ↥(full d e a)} (D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x)
    (P : Handles G.D (Slice Z (full d e a) h))
    (E₀ : RudolphHandlePeriods.Tests P (forward D) (GaloisField p 2))
    (V : ∀ j, RudolphBookCyclic.Cut (D := F) G.D j D) (I : Words V P) : Prop :=
      let E := values deg.ker p
      let α := abelian deg.ker p
      ∃ (T : E ≃ₗ[ZMod p] E) (r s : ℕ),
        let M := p^(2*r+1)
        let C := center T M s
        (∀ g, α (rotate deg (cls t) g) = T (α g)) ∧ G.S ∣ s ∧ (s : ZMod p) ≠ 0 ∧ T^(M*s) = 1 ∧
      ∃ (U : C ≃ₗ[ZMod p] C) (B : E →+ E →+ C)
        (H : Refinement deg (cls t) Z (action deg T) (action deg U) (α ∘ RudolphTransport.strip m) B),
        let _ := H.add
        let _ := H.top
        U^M = 1 ∧ (∀ g : H.l.ker, p • g = 0) ∧
        let f := RudolphTower.forget Z H.W H.l
        let Y := Slice Z (full d e a) h
        let j := fun c : C => H.e.symm (0,c)
        let N := p^(2*(r+1)+1)
        let k := GaloisField p 2
        ∃ (R : Return F.flow H.W (h ∘ f) H.l (H.π (cls t)) x)
          (i : C(Slice H.W (full d e a) (h ∘ f),Y)) (_ : Finite H.l.ker),
          RudolphMeasured.Total ℝ le R ∧
          (∀ b, (i b).val = f b.val) ∧ (∀ g y, i (R.act g y) = D.act (H.l g) (i y)) ∧
          Enough k (sub Z.proj le) ∧ Enough ℝ (sub H.W.proj le) ∧
          ∃ (c : C₂ Y) (q : H1 k Y ≃ₗ[k] Space G.D k)
            (ω : LinearMap.BilinForm k (H1 k Y)),
            boundary2 c = 0 ∧ Evaluates P c ∧ reads c ω ∧
            RudolphGeometry.conjugates p G rev q ∧
            (∀ u, q (RudolphMeasured.action k D 1 u) = time G.D (fun a => ζ^a) (q u)) ∧
            (∀ z, q (Submodule.Quotient.mk z) = transform E₀ ζ z) ∧
            let b := LinearMap.BilinForm.congr q ω
            let f₀ := q.toLinearMap.comp (restriction k le D.lines 0)
            let B := marked G.D (LinearMap.range f₀)
            let W := cups B b f₀
            ω.Nondegenerate ∧ (∀ x u v, b (weight G.D x u) v = b u (weight G.D x v)) ∧
            (∀ x u v, b (q u) (weight G.D x (q v)) =
              ∑ a, x (P.node a) * formAt P.g (P.rows k u) (P.rows k v) a) ∧
            RudolphOriented.preserves (D.act 1) c ∧
            ∃ (L : Lifts i (RudolphTogether.action0 R)) (w : C₄ ↥(Z.proj ⁻¹' RudolphFilled.K d e a))
              (u : C₄ ↥(H.W.proj ⁻¹' RudolphFilled.K d e a)),
              let y := L.tri c
              let P₀ := LinearMap.range (restriction k le D.lines 0)
              boundary2 y = 0 ∧ (∀ g, RudolphOriented.preserves (R.act g) y) ∧
              Filling D.lines (sub Z.proj le) (fun x => h x.val) c w ∧
              Filling R.lines (sub H.W.proj le) (fun x => h (f x.val)) y u ∧
              P₀ ≤ ω.orthogonal P₀ ∧
              ∃ (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) P.home.val) (z : Fin G.N → C),
                (∀ l, U (z l) = z l ∧ (∀ g, AddCommute g (j (z l)).val) ∧
                  ∀ c, H.π (project reg base (RudolphBookLoops.based (V l) (I.u l) c (I.a l c))) = (j (z l)).val) ∧
                Relations (p := p) B W z ∧
                  ω.orthogonal P₀ = P₀ ∧ Classified p B W z ∧
                  ∃ pts : ∀ l, least B W l →
                    Points B W l p s (r+1) (T^(N*B.copies l)).toLinearMap
                      (C ⧸ Submodule.span (ZMod p) ({z l} : Set C)),
                    (∀ l hl, Agrees (L := B) i (fun j c side => seam (V j) (RudolphRings.rim side) c)
                      (R.act (RudolphOnSheets.motion p (r+1) (B.copies l) (H.π (cls t)) (j (z l)).val))
                      (pts l hl)) ∧
                      let rims : RudolphCaps5Moves.Rims B Y := fun j c side =>
                        seam (V j) (RudolphRings.rim side) c
                      let motion := fun l => R.act (RudolphOnSheets.motion p (r+1)
                        (B.copies l) (H.π (cls t)) (j (z l)).val)
                      Region V s {b | D.act s b = b} ∧
                      (∀ l hl, Report i rims (motion l) y
                        (LinearMap.range (restriction ℝ le R.lines 0)) (pts l hl) ∧
                        ∀ A, Region V s A →
                          (∀ b ∈ i ⁻¹' A, (motion l)^[s] b ≠ b ∧ (motion l)^[s*p] b = b) ∧
                          Nonempty (Capped i rims (motion l) (i ⁻¹' A) (pts l hl))) ∧
                      let down := fun l => D.act (H.l (RudolphOnSheets.motion p (r+1)
                        (B.copies l) (H.π (cls t)) (j (z l)).val))
                      (∀ l, ∀ hl : least B W l, RudolphLocal6.Essential y ∧
                        RudolphExamine6.Test i rims (motion l) y (pts l hl) (trim V) (down l) ∧
                        RudolphRealize7.Realized i rims (motion l) y (pts l hl) (trim V) ∧
                        (¬ Compare i rims (motion l) y (pts l hl) →
                          RudolphFull6.Missing i rims (motion l) y (pts l hl) (trim V))) ∧
                      (∀ l hl, RudolphStationary7.Witness i rims (motion l) y (pts l hl) (trim V)) ∧
                      ∃ (_ : Finite E) (_ : Finite C),
                      ((∃ j, v j ≠ 0) → ∃ l hl,
                        RudolphDirection7.Same B W l ∧
                        RudolphDirection7.directed (B.positive (B.root l)) 0
                          (RudolphZSurface.total B W (pts l hl)) ∧
                        RudolphLocus7.Fails i rims (motion l) (i ⁻¹' trim V) (pts l hl) ∧
                        ¬ Compare i rims (motion l) y (pts l hl) ∧
                        RudolphRecord8.Barrier i rims (motion l) y (pts l hl) (trim V) ∧
                        RudolphLimit9.Blocked i rims (motion l) y (pts l hl) (trim V) (down l) ∧
                        RudolphFull6.Missing i rims (motion l) y (pts l hl) (trim V)) ∧
                      ((∀ l hl, RudolphZSurface.total B W (pts l hl) = 0) → ∀ i, v i = 0) ∧
                      ((∀ l hl, Compare i rims (motion l) y (pts l hl)) → ∀ i, v i = 0)

set_option maxHeartbeats 5000000 in
abbrev Defect_Stmt : Prop :=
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
    ∀ {rad}, Tube d e rad → 0 < a → a < rad → IsPathConnected (full d e a) →
    Based t F.phase F.flow → Good Z (AddMonoidHom.id ℤ) h →
    ∀ {J : Slice Z (full d e a) h ≃ₜ ↥(page F.phase)}, RudolphCaps5Select.Stable G J V →
    RudolphDefect7.Defect7 (F := F) G v ζ rev le t Z m reg h D P E₀ V I →
    Least9 (F := F) G v ζ rev le t Z m reg h D P E₀ V I

end Frontier.RudolphLeast9
end
end

section
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphStage9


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
          Layout W e a s ↥S i j ∧ RudolphConnector9.Linked9 W e a s i j ∧ Fits i j A Q ∧ Matches s Q.phase Q.flow ∧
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
                        RudolphLeast9.Least9 (F := B) G v ζ rev le t' Z m reg h D Q T V I)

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
    HasSum xs k → RudolphConnector9.Grove9 W k → Active G v ζ rev W A k d ρ

end Frontier.RudolphStage9
end
end

section
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphFinish9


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
abbrev Current_Stmt : Prop :=
  ∀ {n : ℕ} (K : Fin n → Loop) (a : Fin n → ℤ),
    (∀ i, Algebraic (K i)) → (∀ i, ¬ Isotopic (K i) standard) →
    (∀ i j, Isotopic (K i) (K j) → i = j) →
    ∀ {m : ℕ} (idx : Fin m → Fin n) (pos : Fin m → Bool),
    (∀ i, count idx pos i = a i) →
    ∀ k d, HasSum (List.ofFn (occurrence K idx pos)) k → Disk k d →
    RudolphAnnulus8M.Compare_Stmt ∧ RudolphAnnulus8M.Ray_Stmt ∧
    (Rudolph ↔ RudolphClassical6Types.ZeroRelations) ∧
    (Rudolph ↔ RudolphOrientedLink.BoundaryRudolph) ∧
    ∃ (G : RudolphSmoothSigned.Diagram K idx pos) (p : ℕ) (_ : Fact p.Prime)
      (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D)),
      RudolphLagFinish.Selected G a p ζ rev ∧ Exterior k d p G.S ∧ Cap G a ζ rev ∧
      ∀ᶠ ρ in 𝓝[>] (0:ℝ),
        (∀ i, let R := G.rep i
          RudolphCableChain.Installed R.m R.a ρ (K i) R.ts standard) ∧
        RudolphImageScope.ImageSum (List.ofFn (RudolphImageScope.signed G ρ)) k ∧
        ∃ W A, Sources G ρ W A ∧
          (∀ j, RudolphForest8.Bright (occurrence K idx pos j) (W j)) ∧
          (∀ j, let R := G.rep (idx j)
            ∃ h C, RudolphSignedBook.Transports (RudolphBookNest.model R.a ρ R.ts) (W j) (1/4) (pos j) h ∧
              RudolphSignedBook.Preserves h C (A j) ∧
              RudolphTower9.Complete R.m R.a ρ R.ts C) ∧
          RudolphConnector9.Grove9 W k ∧ RudolphStage9.Active G a ζ rev W A k d ρ

end Frontier.RudolphFinish9
end
end
