module

public import Frontier.RudolphSplit6.Proofs
public import Frontier.RudolphLocal6.Proofs
public import Frontier.RudolphCohom6Cup.Proofs
public import Frontier.RudolphCohom6Actual.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphExamine6
open Frontier.RudolphCircle Frontier.RudolphCohom6Radial Frontier.RudolphDual4Coordinates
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

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    

def Test (i : C(Y,X)) (a : Rims L X) (v : Y ≃ₜ Y) (y : C₂ Y)
    (P : Points L f l p s r T Q) (A : Set X) (g : X → X) : Prop :=
  let U := i ⁻¹' A
  ∃ (D : Capped i a v U P) (C : Collar U D.γ) (b : LinearMap.BilinForm ℝ (H1 ℝ Y)),
    reads y b ∧ b.Nondegenerate ∧ b.orthogonal (vanishing U) = vanishing Uᶜ ∧
    vanishing U ≤ b.orthogonal (vanishing U) ∧
    let H := Page b (vanishing U)
    FiniteDimensional ℝ H ∧
    ∃ (ω : LinearMap.BilinForm ℝ H) (t : Module.End ℝ H)
      (e : H ≃ₗ[ℝ] H1 ℝ (Space D.γ)) (d : C₂ (Space D.γ)),
      let u := pull ℝ (⟨D.w,D.w.continuous⟩ : C(Space D.γ,_))
      let η := LinearMap.BilinForm.congr e ω
      Descends b (vanishing U) (pull ℝ (⟨v,v.continuous⟩ : C(Y,Y))) ω t ∧
      ω.Nondegenerate ∧ (∀ x z, ω x z = -ω z x) ∧
      (∀ x z, ω (t x) (t z) = ω x z) ∧ t^(s*p) = 1 ∧
      (∃ M : Submodule ℝ H, ω.orthogonal M = M ∧ ∀ x ∈ M, t x ∈ M) ∧
      (∃ J : H ≃ₗ[ℝ] H, Compatible ω J t ∧ signed J t = 0) ∧
      (∀ x : b.orthogonal (vanishing U),
        pull ℝ (attach D.γ) (e (projection b _ x)) = pull ℝ (inc U) x.val) ∧
      (∀ x, e (t x) = u (e x)) ∧ boundary2 d = 0 ∧ Pairing C y d ∧ reads d η ∧
      (Split A g → (exceptional D.w).Finite ∧ Nonempty (Index D.w) ∧
        ∀ (I : Index D.w) (θ : Choice (Space D.γ)), ∃ R : Roster D I, Uses R θ) ∧
      (Periods D η u → Compare i a v y P)

abbrev Test_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
     [T2Space X] [T2Space Y] [CompactSpace Y]
    {y : C₂ Y} {W : Submodule ℝ (H1 ℝ Y)} {A : Set X} {g : X → X},
    RudolphOrbit5.Calculus A → 0 < s → IsCoveringMap i → Semiconj i v g →
    Thick (Y × Circle) → boundary2 y = 0 → Essential y → Report i a v y W P →
    Nonempty (Capped i a v (i ⁻¹' A) P) →
    (∀ D : Capped i a v (i ⁻¹' A) P, Nonempty (Collar (i ⁻¹' A) D.γ)) →
      Test i a v y P A g

abbrev Character_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
     {A : Set Y} {D : Capped i a v A P}
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ω : LinearMap.BilinForm ℝ V} {U : Module.End ℝ V} {J : V ≃ₗ[ℝ] V},
    (∀ x z, ω x z = -ω z x) → Compatible ω J U →
    Periods D ω U → ∀ [Finite E] [Finite Q], signed J U = total L f P

end Frontier.RudolphExamine6
end
