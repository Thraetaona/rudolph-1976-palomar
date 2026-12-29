module

public import Frontier.RudolphForm5.Proofs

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

namespace Frontier.RudolphReduce5

open Frontier.RudolphRealCut Frontier.RudolphReduction
variable {V : Type} [AddCommGroup V] [Module ℝ V]

abbrev cuts (b : LinearMap.BilinForm ℝ V) (J : Submodule ℝ V) :=
  J.comap (b.orthogonal J).subtype

abbrev Page (b : LinearMap.BilinForm ℝ V) (J : Submodule ℝ V) :=
  ↥(b.orthogonal J) ⧸ cuts b J

abbrev projection (b : LinearMap.BilinForm ℝ V) (J : Submodule ℝ V) :=
  (cuts b J).mkQ

def Descends (b : LinearMap.BilinForm ℝ V) (J : Submodule ℝ V)
    (t : Module.End ℝ V) (ω : LinearMap.BilinForm ℝ (Page b J)) (U : Module.End ℝ (Page b J)) :=
  (∀ x y, ω (projection b J x) (projection b J y) = b x.val y.val) ∧
  (∀ x y : b.orthogonal J, t x.val = y.val → U (projection b J x) = projection b J y)

abbrev Reduce_Stmt : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : LinearMap.BilinForm ℝ V) (t : V ≃ₗ[ℝ] V) (L J : Submodule ℝ V),
    b.Nondegenerate → (∀ x y, b x y = -b y x) → b.orthogonal L = L →
    J ≤ b.orthogonal J → (∀ x y, b (t x) (t y) = b x y) →
    (∀ x, t x ∈ J ↔ x ∈ J) → (∀ x ∈ L, t x ∈ L) →
    ∃ (ω : LinearMap.BilinForm ℝ (Page b J)) (U : Module.End ℝ (Page b J)),
    Descends b J t.toLinearMap ω U ∧
    ω.Nondegenerate ∧ (∀ x y, ω x y = -ω y x) ∧ (∀ x y, ω (U x) (U y) = ω x y) ∧
    ∃ S : Surgery b t.toLinearMap ω U, S.seam = J ∧
    ∃ A : Submodule ℝ (Page b J), ω.orthogonal A = A ∧ (∀ x ∈ A, U x ∈ A) ∧
      ∀ x : b.orthogonal J, (projection b J x ∈ A ↔ x.val ∈ reduced b L J)

abbrev Order_Stmt : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) (J : Submodule ℝ V)
    (t : Module.End ℝ V) (ω : LinearMap.BilinForm ℝ (Page b J)) (U : Module.End ℝ (Page b J)),
    Descends b J t ω U → (∀ x ∈ b.orthogonal J, t x ∈ b.orthogonal J) →
    ∀ m : ℕ, (U^m = 1 ↔ ∀ x ∈ b.orthogonal J, (t^m) x - x ∈ J)

end Frontier.RudolphReduce5
end
