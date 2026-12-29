module

public import Frontier.RudolphAngle8.Proofs
public import Frontier.RudolphRecord8.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphLive8



open Frontier.RudolphSpace Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphFilled Frontier.RudolphHeight
  Frontier.RudolphPhase Frontier.RudolphTowers Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphTower Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphLift
  Frontier.RudolphTransport Frontier.RudolphSeamOrbit Frontier.RudolphHandleCups
  Frontier.RudolphPageDual Frontier.RudolphZSurface Frontier.RudolphLagFinish

open Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphDeck5


open Frontier.RudolphLocal6 Frontier.RudolphZSurface Frontier.RudolphCaps5Mount
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphCaps5Actual
  Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphRings
  Frontier.RudolphCaps5Select Frontier.RudolphCohom6Blocks Frontier.RudolphRetain7
  Frontier.RudolphPatch7 Frontier.RudolphSense8F Frontier.RudolphSense8E
  Frontier.RudolphMesh8 Frontier.RudolphBridge8 Frontier.RudolphModel5
  Frontier.RudolphRecord8 Frontier.RudolphCohom6Collar
open Frontier.RudolphSmoothSigned Frontier.RudolphBookGlue Frontier.RudolphCaps5Arcs
  Frontier.RudolphPlaces Frontier.RudolphHelix Frontier.RudolphCohom6Disks
abbrev Prep_Stmt : Prop :=
  ∀ {d e rad a}, Tube d e rad → 0 < a → a < rad → IsPathConnected (full d e a) →
    ∀ {x : ↥(complement d)} {deg : Travel x →+ ℤ} {t : Path x x}
      {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ} {h : Z.TotalSpace → ℝ}
      {φ : C(↥(full d e a),Circle)} {F : Motion ↥(full d e a)},
      Based t φ F → Meridian deg (cls t) → Regular deg Z → Good Z (AddMonoidHom.id ℤ) h →
      ∀ {E V : Type} [AddCommGroup E] [AddCommGroup V]
        {R₀ : RudolphLift.Action (Travel x) E} {U : RudolphLift.Action (Travel x) V}
        {α : Travel x → E} {B : E →+ E →+ V} (H : Refinement deg (cls t) Z R₀ U α B),
        let _ := H.add
        let _ := H.top
        let f := RudolphTower.forget Z H.W H.l
        let Y := Slice Z (full d e a) h
        ∀ (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
          (R : Return F H.W (h ∘ f) H.l (H.π (cls t)) x)
          (i : C(Slice H.W (full d e a) (h ∘ f),Y)) (_ : Finite H.l.ker),
          (∀ b, (i b).val = f b.val) → (∀ g y, i (R.act g y) = D.act (H.l g) (i y)) →
          let X := Slice H.W (full d e a) (h ∘ f)
          PathConnectedSpace Y ∧ T2Space X ∧ CompactSpace X ∧ Thick (X × Circle) ∧
            Principal i (action0 R)
abbrev Live_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}, Stable G J V →
    ∀ [PathConnectedSpace (Slice Z A h)],
    ∀ {E Q : Type} [AddCommGroup E] [AddCommGroup Q] {p s r : ℕ} [Fact p.Prime]
      [Module (ZMod p) E] {T : E →ₗ[ZMod p] E} {k M : Type} [Field k] [AddCommGroup M]
      [Module k M] {f : (Fin G.N → k) →ₗ[k] M} {l : Fin G.N}
      {W : Submodule k (RudolphXPage.Space G.D k)}
      {i : C(Y,Slice Z A h)} {v : Y ≃ₜ Y} {P : Points (marked G.D W) f l p s r T Q},
      ∀ {G₀ : Type} [AddGroup G₀] [Finite G₀] {T₀ : G₀ → C(Y,Y)}, Principal i T₀ → Thick (Y × Circle) →
      ∀ (L : Lifts i T₀) (a : C₂ (Slice Z A h)), boundary2 a = 0 → Essential (L.tri a) →
      let rims : Rims (marked G.D W) (Slice Z A h) := fun j c side => seam (V j) (rim side) c
      let U := i ⁻¹' trim V
      Barrier i rims v (L.tri a) P (trim V) →
      ∃ (D : Capped i rims v U P) (J : Patch U D.γ) (d : C₂ (Space D.γ))
        (ω : LinearMap.BilinForm ℝ (H1 ℝ (Space D.γ))) (_ : Blocks d ω)
        (_ : Fintype (Keys i rims)),
        Retained J (L.tri a) d ∧ reads d ω ∧
        RudolphTrace8A.Reads ω (pull ℝ ⟨D.w,D.w.continuous⟩) 0 ∧
        ∀ F : C(Space D.γ,OnePoint ℂ), Cover F D.w →
        ∃ (ι : Type) (_ : Fintype ι) (A B perm : Equiv.Perm ι) (pos neg : ι → Tri (Space D.γ)),
          Mosaic F D.w A B perm pos neg ∧ boundary2 (RudolphTile8.cycle pos neg) = 0 ∧
          ∀ (z : ∀ j, Fin (G.D.copies j) → C₁ Circle) (u : C₂ ↥U) (b : Keys i rims → C₂ Disc),
            (∀ j c, boundary1 (z j c) = 0) →
            push₁ (inc U) (boundary2 u) = -L.edge (ends V z) →
            (∃ g, RudolphTile8.cycle pos neg - capped D.γ u b = boundary3 g) →
            ¬ Labels A B perm (RudolphEichler.turn P)

end Frontier.RudolphLive8
end
