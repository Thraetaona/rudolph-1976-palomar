module

public import Frontier.RudolphPull9.Proofs
public import Frontier.RudolphWeight9K.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4400000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphLimit9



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

open Frontier.RudolphAction9 Frontier.RudolphDown9 Frontier.RudolphExtend9
  Frontier.RudolphBranch9 Frontier.RudolphLabels9 Frontier.RudolphWeight9B
def Blocked {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    (i : C(Y,X)) (a : Rims L X) (v : Y ≃ₜ Y) (y : C₂ Y) (P : Points L f l p s r T Q)
    (A : Set X) (g : X ≃ₜ X) : Prop :=
    let U := i ⁻¹' A
    ∃ (D : Capped i a v U P) (J : Patch U D.γ) (d : C₂ (Space D.γ))
      (ω : LinearMap.BilinForm ℝ (H1 ℝ (Space D.γ))) (_ : Blocks d ω)
      (_ : Fintype (Keys i a)) (_ : Collar U D.γ),
      Retained J y d ∧ reads d ω ∧
      RudolphTrace8A.Reads ω (pull ℝ ⟨D.w,D.w.continuous⟩) 0 ∧
      ∃ (δ : Slot L → C(Circle,↥A)) (π : C(Space D.γ, Space δ)) (u : Space δ ≃ₜ Space δ),
        Oriented a δ ∧ Function.Injective (fun b : Slot L × Circle => δ b.1 b.2) ∧
        Extends D.γ δ p (RudolphDown9.project i A) slot π ∧
        Function.Surjective π ∧ IsOpenMap π ∧ (∀ y, (π ⁻¹' {y}).Finite) ∧
        IsCoveringMapOn π (Branch δ)ᶜ ∧ π ⁻¹' Branch δ = Branch D.γ ∧
        Acts δ g u ∧ Function.Semiconj π D.w u ∧
        (∀ b z, u (disk δ (slot b) z) =
          disk δ (slot (D.frames.next b)) (rotate (D.frames.delta b ^ p) z)) ∧
        (∀ x, u^[s*p] x = x) ∧
        (¬ ∃ F : C(Space D.γ,OnePoint ℂ), Cover F D.w ∧ ∀ b, ∃ c, Germ F c (disk D.γ b)) ∧
        ¬ ∃ F : C(Space δ,OnePoint ℂ), Cover F u ∧ ∀ b, ∃ c, Germ F c (disk δ b)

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
      let _U := i ⁻¹' trim V
      ∀ (g : Slice Z A h ≃ₜ Slice Z A h), (∀ y, i (v y) = g (i y)) → 0 < s →
      (∀ y, Function.Injective (fun b => T₀ b y)) →
      Barrier i rims v (L.tri a) P (trim V) →
      Blocked i rims v (L.tri a) P (trim V) g

end Frontier.RudolphLimit9
end
