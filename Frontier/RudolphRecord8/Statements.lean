module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphMesh8.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 5000000
noncomputable section
namespace Frontier.RudolphRecord8


open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
open Frontier.RudolphList6 Frontier.RudolphXHodge
open Frontier.RudolphMark6 Frontier.RudolphSplit6 Frontier.RudolphCohom6Cup
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Restrict Frontier.RudolphLocal6
  Frontier.RudolphLocal5 Frontier.RudolphReduce5 Frontier.RudolphMarked5
  Frontier.RudolphModel5 Frontier.RudolphSingular Frontier.RudolphPageH1
  Frontier.RudolphStokes Frontier.RudolphOriented Frontier.RudolphPageCups
open Frontier.RudolphCircle Frontier.RudolphCohom6Radial Frontier.RudolphDual4Coordinates
open Frontier.RudolphExamine6 Frontier.RudolphCohom6Blocks Frontier.RudolphCohom6Parts

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
     {y : C₂ Y} {A : Set X} {g : X → X}
open Frontier.RudolphFrame6 Frontier.RudolphFailure6

open Frontier.RudolphFull6 Frontier.RudolphPatch7 Frontier.RudolphRetain7
  Frontier.RudolphActual7 Frontier.RudolphReturn7J Frontier.RudolphReturn7N
  Frontier.RudolphCross5 Canon

open Frontier.RudolphRealize7 Frontier.RudolphDiagonal7 Frontier.RudolphFixed7

open Frontier.RudolphStationary7 Frontier.RudolphDirection7 Frontier.RudolphMesh8
def Barrier (i : C(Y,X)) (a : Rims L X) (v : Y ≃ₜ Y) (y : C₂ Y)
    (P : Points L f l p s r T Q) (A : Set X) : Prop :=
  let U := i ⁻¹' A
  ∃ (D : Capped i a v U P) (C : Collar U D.γ) (b : LinearMap.BilinForm ℝ (H1 ℝ Y)),
    reads y b ∧ b.Nondegenerate ∧ b.orthogonal (vanishing U) = vanishing Uᶜ ∧
    vanishing U ≤ b.orthogonal (vanishing U) ∧
    let H := Page b (vanishing U)
    FiniteDimensional ℝ H ∧
    ∃ (ω : LinearMap.BilinForm ℝ H) (t : Module.End ℝ H)
      (e : H ≃ₗ[ℝ] H1 ℝ (Space D.γ)) (d₀ : C₂ (Space D.γ)),
      let u := pull ℝ (⟨D.w,D.w.continuous⟩ : C(Space D.γ,_))
      let η := LinearMap.BilinForm.congr e ω
      Descends b (vanishing U) (pull ℝ (⟨v,v.continuous⟩ : C(Y,Y))) ω t ∧
      ω.Nondegenerate ∧ (∀ x z, ω x z = -ω z x) ∧
      (∀ x z, ω (t x) (t z) = ω x z) ∧ t^(s*p) = 1 ∧
      (∃ M : Submodule ℝ H, ω.orthogonal M = M ∧ ∀ x ∈ M, t x ∈ M) ∧
      (∃ J : H ≃ₗ[ℝ] H, Compatible ω J t ∧ signed J t = 0) ∧
      (∀ x : b.orthogonal (vanishing U),
        pull ℝ (attach D.γ) (e (projection b _ x)) = pull ℝ (inc U) x.val) ∧
      (∀ x, e (t x) = u (e x)) ∧ boundary2 d₀ = 0 ∧ Pairing C y d₀ ∧ reads d₀ η ∧
      (Periods D η u → Compare i a v y P) ∧
      ∃ (J : Patch U D.γ) (d : C₂ (Space D.γ)) (B : Blocks d η),
        boundary2 d = 0 ∧ Retained J y d ∧ reads d η ∧ η.Nondegenerate ∧
        (∀ c : Coordinates, Matches c →
          ∃ h, chainBoundary (Space D.γ × Circle) ℤ 3 h =
            sweep c (push₂ ⟨D.w,D.w.continuous⟩ d) - sweep c d) ∧
        (∀ q, q ∈ B.finite ∧ (B.form q).Nondegenerate ∧
          (∃ a : U, a.val ∈ interior U ∧ base D.γ a ∈ part q) ∧
          (∀ x ∈ part q, ∀ c : Coordinates, Matches c → ∀ z : Circle,
            ¬ IsRelNull ∅ {(x,z)} (sweep c (push₂ (inc (part q)) (B.cycle q))))) ∧
        (∀ q x z, B.form q (pull ℝ (arrow D.w q) x) (pull ℝ (arrow D.w q) z) =
          B.form (RudolphCohom6Parts.next D.w q) x z) ∧
        RudolphTrace8A.Reads η u 0 ∧
        ¬ Mesh d (⟨D.w,D.w.continuous⟩ : C(Space D.γ,_)) (RudolphEichler.turn P) ∧
        (exceptional D.w).Finite ∧ Geometric D ∧
        (∀ (I : Index D.w) (θ : Choice (Space D.γ)), ∃ R : Roster D I, Uses R θ) ∧
        ∃ (K : H1 ℝ (Space D.γ) ≃ₗ[ℝ] H1 ℝ (Space D.γ)) (I : Index D.w),
          Compatible η K u ∧ (∀ q x, K (cut B q x) = cut B q (K x)) ∧
          (∀ q, RudolphCohom6Parts.next D.w q ≠ q →
            LinearMap.trace ℝ _ (cut B q * (K.toLinearMap * u)) = 0) ∧
          stationary B D.w (K.toLinearMap * u) = 0 ∧ Complete I ∧
          ∀ θ : Choice (Space D.γ), ∃ R : Roster D I, Uses R θ ∧
            ∀ H : Balance R, Fixed (fun u => (charts R H u).curve) B D.w K →
              Compare i a v y P

abbrev Block_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {y : C₂ Y} {A : Set X}, 
    ∀ [Finite E] [Finite Q], Witness i a v y P A →
    directed (L.positive (L.root l)) 0 (total L f P) → Barrier i a v y P A
abbrev Center_Stmt : Prop :=
  ∀ {E Q : Type}
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {P : Points L f l p s r T Q} [Finite E] [Finite Q],
    let _ : ∀ j c b, Fintype (CentersOf (P.actions j c b)) :=
      fun j c b => Fintype.ofFinite (CentersOf (P.actions j c b))
    (∑ t : Center P, Real.cot (Real.pi * RudolphEichler.turn P t)) = total L f P

end Frontier.RudolphRecord8
end
