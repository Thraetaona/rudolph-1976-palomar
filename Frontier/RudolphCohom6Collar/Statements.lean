module

public import Frontier.RudolphCohom6Locus.Proofs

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
namespace Frontier.RudolphCohom6Collar

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5
open Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Locus Frontier.RudolphCohom6Restrict

structure Collar (A : Set X) (γ : B → C(Circle,↥A)) where
  U : Set X
  opened : IsOpen U
  trim : A ⊆ U
  closed : IsClosed A
  r : C(↥U,↥A)
  fixes : ∀ x : A, r ⟨x.val,trim x.property⟩ = x
  deformation : (inc U).Homotopic ((inc A).comp r)
  joint : Function.Injective (fun p : B × Circle => γ p.1 p.2)
  lands : ∀ x : U, x.val ∉ A → ∃ b z, r x = γ b z
  slide : ∀ b, ∃ t : C(Circle,↥Aᶜ), ((inc A).comp (γ b)).Homotopic ((inc Aᶜ).comp t)

abbrev Extend_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [T2Space X] [Finite B] {A : Set X}
    {γ : B → C(Circle,↥A)}, Collar A γ → ∀ x : H1 ℝ ↥A,
      (∀ b, pull ℝ (γ b) x = 0) → ∃ y ∈ vanishing Aᶜ, pull ℝ (inc A) y = x

abbrev Cover_Stmt : Prop :=
  ∀ {X B : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [Finite B]
    {A : Set X} {γ : B → C(Circle,↥A)}, Collar A γ →
    ∀ {c : Coordinates}, Matches c → Thick (X × Circle) → ∀ a : C₂ X, boundary2 a = 0 →
    (∀ x, ¬ IsRelNull ∅ {x} (sweep c a)) → ∀ b : LinearMap.BilinForm ℝ (H1 ℝ X),
    reads a b → b.orthogonal (vanishing A) = vanishing Aᶜ ∧
    LinearMap.range (pull ℝ (attach γ)) =
      Submodule.map (pull ℝ (inc A)) (b.orthogonal (vanishing A))

end Frontier.RudolphCohom6Collar
end
