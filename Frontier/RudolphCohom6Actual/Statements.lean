module

public import Frontier.RudolphCohom6Band.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Actual

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Frontier.RudolphCohom6Collar Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic
  Frontier.RudolphCaps5Open Frontier.RudolphCohom6Restrict Filter
open Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Moves
  Frontier.RudolphTowers Frontier.RudolphPlaces Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphRings Frontier.RudolphBookLoops Frontier.RudolphMonodromy
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphCaps5Actual
  Frontier.RudolphCaps5Select Frontier.RudolphBookGlue Frontier.RudolphYLine
  Frontier.RudolphZSurface Frontier.RudolphRimAction Frontier.RudolphHelix

abbrev Components_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {i : C(Y,X)},
    IsCoveringMap i → ∀ (a : C(Circle,X)) y, i y ∈ range a → ∃ U : Part i a, y ∈ U.val

abbrev Actual_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}, Stable G J V →
    ∀ {E Q : Type} [AddCommGroup E] [AddCommGroup Q] {p s r : ℕ} [Fact p.Prime]
      [Module (ZMod p) E] {T : E →ₗ[ZMod p] E} {k M : Type} [Field k] [AddCommGroup M]
      [Module k M] {f : (Fin G.N → k) →ₗ[k] M} {l : Fin G.N}
      {W : Submodule k (RudolphXPage.Space G.D k)}
      {i : C(Y,Slice Z A h)} {v : Y ≃ₜ Y} {P : Points (marked G.D W) f l p s r T Q},
      IsCoveringMap i → ∀ H : Capped (L := marked G.D W) i
        (fun j c side => seam (V j) (rim side) c) v (i ⁻¹' trim V) P,
        Nonempty (Collar (i ⁻¹' trim V) H.γ)

end Frontier.RudolphCohom6Actual
end
