module

public import Frontier.RudolphRings.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphResolution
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

def Raised (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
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
          RudolphPassage.Offer G v ζ rev m reg le D T r s H R i ∧
          (∀ l, ∀ (V : RudolphBookCyclic.Cut (D := F) G.D l D)
            (c : Fin (G.D.copies l)) (side : Bool) (z : C),
            let d := G.D.copies l
            let w := ((p-1)/2) • central H z
            let G := RudolphOnSheets.motion p (r+1) d (H.π (cls t)) (central H z)
            let Q := C ⧸ Submodule.span (ZMod p) ({z} : Set C)
            let A' := RudolphRings.ring V c side
            ∀ y ∈ A', let Y := ↥(i ⁻¹' {y})
            ∀ b : Y,
              (z ≠ 0 → 3 < p → (s : ZMod p) ≠ 0 →
                (R.act ((N*d) • H.π (cls t)))^[s] b.val = b.val ∧
                ((R.act G)^[s] b.val).val = deck H.W (s • w) b.val.val ∧
                (R.act G)^[s] b.val ≠ b.val ∧ R.act G b.val ≠ b.val) ∧
              ∃ (a : Path (D.act (H.l G) y) y) (e : H.l.ker ≃ Y) (step : Y → Y),
                (∀ t, a t ∈ A') ∧ e 0 = b ∧ (∀ v, (e v).val.val = deck H.W v.val b.val.val) ∧
                Runs i R G step a ∧ (∀ q : Y, (step^[s] q).val.val = deck H.W (s • w) q.val.val) ∧
                ∃ O : Orbit (T^(N*d)).toLinearMap Q s,
                  ∀ q : Y, centers (T^(N*d)).toLinearMap O.a O.f (chart H z (e.symm q)) =
                    chart H z (e.symm (step q))) ∧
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
            (RudolphOriented.preserves (D.act 1) c →
            ∃ (L : Lifts i (RudolphTogether.action0 R)) (w : C₄ ↥(Z.proj ⁻¹' RudolphFilled.K d e a))
              (u : C₄ ↥(H.W.proj ⁻¹' RudolphFilled.K d e a)),
              let y := L.tri c
              let P₀ := LinearMap.range (restriction k le D.lines 0)
              boundary2 y = 0 ∧ (∀ g, RudolphOriented.preserves (R.act g) y) ∧
              Filling D.lines (sub Z.proj le) (fun x => h x.val) c w ∧
              Filling R.lines (sub H.W.proj le) (fun x => h (f x.val)) y u ∧
              P₀ ≤ ω.orthogonal P₀ ∧
              ∀ (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) P.home.val) (S : ∀ l, Seams P (forward D) l),
              ∃ z : Fin G.N → C,
                (∀ l, U (z l) = z l ∧ (∀ g, AddCommute g (j (z l)).val) ∧
                  ∀ a, H.π (project reg base ((S l).loop a)) = (j (z l)).val) ∧
                Relations (p := p) B W z ∧
                (∃ test : (values deg.ker p →+ ZMod p) → H1 k ↥(Z.proj ⁻¹' RudolphFilled.K d e a),
                  Submodule.span k (Set.range test) = ⊤ ∧
                  ∀ l χ ξ, algebraMap (ZMod p) k ((-(B.copies l • (z l).val)) χ ξ) =
                    RudolphWeights.label B W l (test χ) (test ξ)) ∧
                (∀ l, least B W l → z l ≠ 0) ∧
                (RudolphNodeData.Touch k le D P w →
                  ω.orthogonal P₀ = P₀ ∧ Classified p B W z ∧
                  (∀ l c,
                    let J := ↥(i ⁻¹' {P.home})
                    ∃ step : J → J,
                      (∀ b : J, ∃ q : Path b.val (step b).val, ∀ t, i (q t) = (S l).loop c t) ∧
                      (∀ b : J, ∀ n : ℕ, (step^[n] b).val.val = deck H.W (n • (j (z l)).val) b.val.val) ∧
                      ∀ b : J, ∀ n : ℕ, step^[n] b = b ↔ p ∣ n) ∧
                  (∀ l, least B W l → ∀ j,
                    (j ∈ RudolphYLine.returning B W l ↔ B.copies j ∣ N*B.copies l ∧
                      ∃ n : ℕ, (s*((p-1)/2)) • z l = n • z j) ∧
                    (j ∈ RudolphYLine.returning B W l →
                      0 < residue p l j ∧ residue p l j < p ∧
                      ((p-1)/2) • z l = residue p l j • z j ∧
                      displacement B W l j p = (residue p l j : ℝ) / p)) ∧
                  (Check ℝ le R y u → (∀ l, least B W l → RudolphNodeData.Cut B W l R T j s (r+1) (z l) y) →
                    ∀ i, v i = 0)))

def Mounted (G : RudolphSmoothSigned.Diagram kn idx pos) (v : Fin n → ℤ)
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
        Raised (F := B) G v ζ rev le t Z m reg h D

/-- Start with the original disk. The same signed occurrence list is used
for the ambient representative change and for the exterior books. -/
abbrev Resolution_Stmt : Prop :=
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
        ∃ W A, Sources G ρ W A ∧ Mounted G a ζ rev W A

end
end Frontier.RudolphResolution
