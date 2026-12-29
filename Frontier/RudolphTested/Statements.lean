module

public import Frontier.RudolphResolution.Proofs
public import Frontier.RudolphAtlas4.Proofs
public import Frontier.RudolphDual4Compact.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTested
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

structure Words {n : ℕ} {L : Forest n} {X : Type} [TopologicalSpace X] {A : Set X}
    {F : RudolphBookGlue.Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    (V : ∀ j, RudolphBookCyclic.Cut (D := F) L j D) (P : Handles L (Slice Z A h)) where
  u : Fin n → Radial
  a : ∀ j c, Path P.home (seam (V j) (u j) c 1)
  parts : ∀ j, Fin (L.copies j) → List (Fin P.g)
  count : ∀ j v, (∑ c, (parts j c).count v) = if L.Below j (P.node v) then 1 else 0
  word : ∀ j c, RudolphZHolonomy.word (records (fun v => cls (P.edge v)) (parts j c)) =
    -cls (RudolphBookLoops.based (V j) (u j) c (a j c))

set_option maxHeartbeats 3000000 in
def Tested (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
    (ζ : GaloisField p 2) (rev : Equiv.Perm (RudolphXPage.Ix G.D))
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ}
    (le : full d e a ⊆ K d e a) {x : ↥(complement d)} (t : Path x x)
    {deg : Travel x →+ ℤ} (Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ)
    (m : Meridian deg (cls t)) (reg : Regular deg Z) (h : Z.TotalSpace → ℝ)
    {F : RudolphBookGlue.Book ↥(full d e a)} (D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x) : Prop :=
      let E := values deg.ker p
      let α := abelian deg.ker p
      ∃ (T : E ≃ₗ[ZMod p] E) (r s : ℕ),
        let M := p^(2*r+1)
        let C := center T M s
        (∀ g, α (rotate deg (cls t) g) = T (α g)) ∧ G.S ∣ s ∧ (s : ZMod p) ≠ 0 ∧ T^(M*s) = 1 ∧
      ∃ (U : C ≃ₗ[ZMod p] C) (B : E →+ E →+ C)
        (H : Refinement deg (cls t) Z (action deg T) (action deg U) (α ∘ strip m) B),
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
          (Oriented (inside H.W.proj (K d e a) (full d e a))
            (RudolphDual4Cover.turns H.reg (K d e a) (H.π (cls t))) → Enough ℝ (sub H.W.proj le)) ∧
          ∀ P : Handles G.D Y, P.relation → ∀ E : RudolphHandlePeriods.Tests P (forward D) k,
          ∃ (c : C₂ Y) (q : H1 k Y ≃ₗ[k] Space G.D k)
            (ω : LinearMap.BilinForm k (H1 k Y)),
            boundary2 c = 0 ∧ Evaluates P c ∧ reads c ω ∧
            RudolphGeometry.conjugates p G rev q ∧
            (∀ u, q (RudolphMeasured.action k D 1 u) = time G.D (fun a => ζ^a) (q u)) ∧
            (∀ z, q (Submodule.Quotient.mk z) = transform E ζ z) ∧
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
              ∀ (V : ∀ j, RudolphBookCyclic.Cut (D := F) G.D j D) (I : Words V P),
              ∃ (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) P.home.val) (z : Fin G.N → C),
                (∀ l, U (z l) = z l ∧ (∀ g, AddCommute g (j (z l)).val) ∧
                  ∀ c, H.π (project reg base (RudolphBookLoops.based (V l) (I.u l) c (I.a l c))) = (j (z l)).val) ∧
                Relations (p := p) B W z ∧
                (Enough k (sub Z.proj le) →
                  ω.orthogonal P₀ = P₀ ∧ Classified p B W z ∧
                  ∃ pts : ∀ l, least B W l →
                    Points B W l p s (r+1) (T^(N*B.copies l)).toLinearMap
                      (C ⧸ Submodule.span (ZMod p) ({z l} : Set C)),
                    (∀ l hl, Agrees (L := B) i (fun j c side => seam (V j) (RudolphRings.rim side) c)
                      (R.act (RudolphOnSheets.motion p (r+1) (B.copies l) (H.π (cls t)) (j (z l)).val))
                      (pts l hl)) ∧
                    (Enough ℝ (sub H.W.proj le) →
                      (∀ l hl, Remains B W l R T j s (r+1) (z l) y (pts l hl)) → ∀ i, v i = 0))

set_option maxHeartbeats 2000000 in
abbrev Test_Stmt : Prop :=
  ∀ {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {G : RudolphSmoothSigned.Diagram kn idx pos} {v : Fin n → ℤ}
    {ζ : GaloisField p 2} {rev : Equiv.Perm (Ix G.D)} , Selected G v p ζ rev →
  ∀
    {d : Loop} {e : OpenPartialHomeomorph E E} {a : ℝ}
    {le : full d e a ⊆ K d e a} {x : ↥(complement d)} {t : Path x x}
    [AddGroup.FG (Travel x)] {deg : Travel x →+ ℤ}
    {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ}
    {m : Meridian deg (cls t)} {reg : Regular deg Z} {h : Z.TotalSpace → ℝ}
    {F : RudolphBookGlue.Book ↥(full d e a)} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    , (∀ c : C₂ (Slice Z (full d e a) h), boundary2 c = 0 → RudolphOriented.preserves (D.act 1) c) →
    RudolphMeasured.Total (GaloisField p 2) le D →
    Refined G v ζ rev le t Z m reg h D → Tested (F := F) G v ζ rev le t Z m reg h D

end
end Frontier.RudolphTested
